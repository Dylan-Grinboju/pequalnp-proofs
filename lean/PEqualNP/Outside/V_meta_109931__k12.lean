import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sort

namespace PEqualNP.Outside.V_meta_109931__k12

namespace Lower

namespace BatchElim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end BatchElim

namespace BatchElim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

end BatchElim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity BatchElim

namespace Meta110484Elimination

def readerCount (k : ℕ) : List Gate → ℕ
  | [] => 0
  | g :: gs => (if k ∈ g.inputs then 1 else 0) + readerCount k gs

theorem readerCount_append (k : ℕ) (a b : List Gate) :
    readerCount k (a ++ b) = readerCount k a + readerCount k b := by
  induction a with
  | nil => simp [readerCount]
  | cons g a ih =>
    simp only [List.cons_append, readerCount, ih]
    omega

theorem readerCount_pos (k : ℕ) (gs : List Gate) :
    0 < readerCount k gs ↔ ∃ g ∈ gs, k ∈ g.inputs := by
  induction gs with
  | nil => simp [readerCount]
  | cons g gs ih =>
    by_cases hg : k ∈ g.inputs
    · constructor
      · intro _; exact ⟨g, List.mem_cons_self, hg⟩
      · intro _
        simp only [readerCount, hg, ite_true]
        omega
    · have heq : readerCount k (g :: gs) = readerCount k gs := by simp [readerCount, hg]
      rw [heq, ih]
      constructor
      · rintro ⟨g', hm, hread⟩
        exact ⟨g', List.mem_cons_of_mem _ hm, hread⟩
      · rintro ⟨g', hm, hread⟩
        rcases List.mem_cons.1 hm with he | hm
        · subst g'
          exact False.elim (hg hread)
        · exact ⟨g', hm, hread⟩

theorem elim_reader_count (n k : ℕ) (gs : List Gate)
    (hnok : ∀ g ∈ gs, NOk g) :
    ∀ (acc : List Stat × List Gate) (b : Bool),
      k < acc.1.length → acc.1.getD k (Sum.inl false) = Sum.inl b →
      (elim n gs acc).2.length + readerCount k gs ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc b hk hb; simp [elim, readerCount]
  | cons g gs ih =>
    intro acc b hk hb
    have hg := hnok g List.mem_cons_self
    have hnext : ∀ g' ∈ gs, NOk g' := fun g' h => hnok g' (List.mem_cons_of_mem _ h)
    have hnextLen : k < (elimStep n acc g).1.length := by
      simp [elimStep]
      omega
    have hnextVal : (elimStep n acc g).1.getD k (Sum.inl false) = Sum.inl b := by
      show (acc.1 ++ [_]).getD k (Sum.inl false) = Sum.inl b
      rw [getD_snoc_ne _ _ _ _ (by omega)]
      exact hb
    have htailLen := ih hnext (elimStep n acc g) b hnextLen hnextVal
    rw [elim_cons, List.length_cons]
    by_cases hread : k ∈ g.inputs
    · have hskip := elimStep_none n acc g hg k hread b hb
      simp only [readerCount, hread, ite_true]
      omega
    · have hkeep : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [readerCount, hread, ite_false]
      omega

theorem tight_reader_split (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c)
    (hfalse : gs.length ≤ (elim n gs (initStats n false, [])).2.length + 1)
    (htrue : gs.length ≤ (elim n gs (initStats n true, [])).2.length + 2) :
    ∃ pre g post, gs = pre ++ g :: post ∧ n ∈ g.inputs ∧ g.op = GateOp.or ∧
      readerCount n pre = 0 ∧ readerCount n post = 0 ∧
      readerCount (n + 1 + pre.length) post = 1 := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra hno
    have hnone : ∀ g ∈ gs, n ∉ g.inputs := fun g hg hi => hno ⟨g, hg, hi⟩
    exact supp_noread n gs (inputSupps (n + 1)) hnone (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hcount := elim_reader_count n n (pre ++ g :: post) hnok (initStats n false, []) false
    (by simp [initStats]) (initStats_last n false)
  simp only [readerCount_append, readerCount, hng, ite_true, List.length_nil, zero_add] at hcount
  have hp : readerCount n pre = 0 := by omega
  have hq : readerCount n post = 0 := by omega
  have hpreNone : ∀ g' ∈ pre, n ∉ g'.inputs := by
    intro g' hm hread'
    have := (readerCount_pos n pre).2 ⟨g', hm, hread'⟩
    omega
  have hpostNone : ∀ g' ∈ post, n ∉ g'.inputs := by
    intro g' hm hread'
    have := (readerCount_pos n post).2 ⟨g', hm, hread'⟩
    omega
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  have hsuccessor : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs := by
    by_contra hnoread
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) hpreNone (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact hpostNone g' hg' ha
      · exact hnoread ⟨g', hg', ha⟩
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length :=
        ⟨fun e => hj (Or.inl e), fun e => hj (Or.inr e)⟩
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1
  have hdecrease := elim_reader_count n (n + 1 + pre.length) post hpostn
    (elimStep n (elim n pre (initStats n (fixBit g), [])) g) c
    (by rw [hBl]; omega) hc
  have hpos := (readerCount_pos (n + 1 + pre.length) post).2 hsuccessor
  have hlength : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  have hbit : fixBit g = true := by
    by_contra hnot
    have hb : fixBit g = false := by cases h : fixBit g <;> simp_all
    have hA := hA2 false
    have hB := hB2 false
    rw [hb] at hdecrease
    rw [hsplit, hlength] at hfalse
    omega
  have hop : g.op = GateOp.or := by
    rcases hgn.1.1 with hand | hor | hnot
    · simp [fixBit, hand] at hbit
    · exact hor
    · have hnot' : g.op = GateOp.not := hnot
      simp [fixBit, hnot'] at hbit
  have hA := hA2 true
  have hB := hB2 true
  rw [hbit] at hdecrease
  rw [hsplit, hlength] at htrue
  exact ⟨pre, g, post, rfl, hng, hop, hp, hq, by omega⟩

theorem normalized_cofactor_limits (n s : ℕ) (f : (Fin (n + 1) → Bool) → Bool)
    (C : Circuit) (ok : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin n → Bool, f (Fin.snoc x b) ≠ f (Fin.snoc y b))
    (hfalse : ∀ t, HasCircuitSize n (fun x : Fin n → Bool => f (Fin.snoc x false)) t →
      s ≤ t + 1)
    (htrue : ∀ t, HasCircuitSize n (fun x : Fin n → Bool => f (Fin.snoc x true)) t →
      s ≤ t + 2) :
    let gs := C.gates.map normGate
    (∀ g ∈ gs, NOk g) ∧
    Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ ∧
    (∀ b c, (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c) ∧
    gs.length ≤ (elim n gs (initStats n false, [])).2.length + 1 ∧
    gs.length ≤ (elim n gs (initStats n true, [])).2.length + 2 := by
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hsize : gs.length ≤ s := by simpa [hgs] using hsz'
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    have hinv : Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
      rw [ofFn_snoc]
      exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
    rw [((hinv).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have hne : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne hne])
    rw [← hevg, ← hevg]
    exact hag
  have reduced (b : Bool) : HasCircuitSize n (fun x : Fin n → Bool => f (Fin.snoc x b))
      (elim n gs (initStats n b, [])).2.length := by
    cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
    | inl c => exact absurd hst (hout b c)
    | inr j =>
      refine ⟨⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
      intro y
      have hy := hval b y
      rw [hst] at hy
      exact hy
  exact ⟨hnok, hsupp, hout, hsize.trans (hfalse _ (reduced false)),
    hsize.trans (htrue _ (reduced true))⟩

theorem reader_none {k : ℕ} {gs : List Gate} (h : readerCount k gs = 0) :
    ∀ g ∈ gs, k ∉ g.inputs := by
  intro g hg hk
  have := (readerCount_pos k gs).2 ⟨g, hg, hk⟩
  omega

theorem support_extend {n : ℕ} (D : ℕ → Prop) (L : List (Finset (Fin (n + 1))))
    (g : Gate) (h : ∀ i, ¬ D i → Fin.last n ∉ L.getD i ∅) :
    ∀ i, ¬ (D i ∨ i = L.length) → Fin.last n ∉ (L ++ [gateSupp L g]).getD i ∅ := by
  intro i hi
  rw [getD_snoc_ne _ _ _ _ (fun he => hi (Or.inr he))]
  exact h i (fun he => hi (Or.inl he))

theorem simpOr_has_true (m : ℕ) (ins : List Stat)
    (hlen : ins.length ≤ 2) (htrue : Sum.inl true ∈ ins) :
    (simpOr m ins).2 = Sum.inl true := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> simp_all [simpOr]

theorem reader_or_true (n : ℕ) (acc : List Stat × List Gate) (g : Gate)
    (hgn : NOk g) (hor : g.op = GateOp.or) (k : ℕ) (hk : k ∈ g.inputs)
    (hc : acc.1.getD k (Sum.inl false) = Sum.inl true) :
    (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl true := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e, hor]
  exact simpOr_has_true _ _ (by simpa using hgn.1.2) (List.mem_map.2 ⟨k, hk, hc⟩)

theorem pivot_reader_and (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c)
    (hfalse : gs.length ≤ (elim n gs (initStats n false, [])).2.length + 1)
    (htrue : gs.length ≤ (elim n gs (initStats n true, [])).2.length + 2) :
    ∃ pre g mid j tail, gs = pre ++ g :: (mid ++ j :: tail) ∧
      g.op = GateOp.or ∧ n ∈ g.inputs ∧ j.op = GateOp.and ∧ (n + 1 + pre.length) ∈ j.inputs ∧
      readerCount n pre = 0 ∧ readerCount n (mid ++ j :: tail) = 0 ∧
      readerCount (n + 1 + pre.length) mid = 0 ∧
      readerCount (n + 1 + pre.length) tail = 0 ∧
      g.inputs ≠ [n, n] ∧ j.inputs ≠ [n + 1 + pre.length, n + 1 + pre.length] := by
  obtain ⟨pre, g, post, rfl, hng, hgop, hpren, hpostn, hcount⟩ :=
    tight_reader_split n gs hnok o hdep hout hfalse htrue
  let k := n + 1 + pre.length
  have hkCount : readerCount k post = 1 := hcount
  obtain ⟨j, hj, hjg⟩ := (readerCount_pos k post).1 (by omega)
  obtain ⟨mid, tail, rfl⟩ := List.append_of_mem hj
  have hnPre := reader_none hpren
  have hnPost := reader_none hpostn
  have hkc : readerCount k mid + (1 + readerCount k tail) = 1 := by
    simpa only [readerCount_append, readerCount, hjg, ite_true] using hkCount
  have hkm : readerCount k mid = 0 := by omega
  have hkt : readerCount k tail = 0 := by omega
  have hkMid := reader_none hkm
  have hkTail := reader_none hkt
  have hg : g ∈ pre ++ g :: (mid ++ j :: tail) := List.mem_append_right _ List.mem_cons_self
  have hgm := hnok g hg
  have hjp : j ∈ mid ++ j :: tail := List.mem_append_right _ List.mem_cons_self
  have hjm := hnok j (List.mem_append_right _ (List.mem_cons_of_mem _ hjp))
  have htail : ∀ z ∈ tail, NOk z := fun z hz =>
    hnok z (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ hz))))

  let A := elim n pre (initStats n true, [])
  let B := elimStep n A g
  let C := elim n mid B
  let E := elimStep n C j
  let q := k + 1 + mid.length
  have ha : A.1.length = k := by simp [A, k, elim_fst_len, initStats]
  have hb : B.1.length = k + 1 := by simp [B, elimStep, ha]
  have hc : C.1.length = q := by simp [C, q, elim_fst_len, hb]
  have he : E.1.length = q + 1 := by simp [E, elimStep, hc]
  have hnstat : A.1.getD n (Sum.inl false) = Sum.inl true := by
    dsimp only [A]
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n true
  have hgstat : B.1.getD k (Sum.inl false) = Sum.inl true := by
    rw [← ha]
    exact reader_or_true n A g hgm hgop n hng hnstat
  have hgmid : C.1.getD k (Sum.inl false) = Sum.inl true := by
    dsimp only [C]
    rw [elim_getD n k _ mid _ (by omega)]
    exact hgstat
  have hskipg : B.2.length = A.2.length := elimStep_none n A g hgm n hng true hnstat
  have hskipj : E.2.length = C.2.length := elimStep_none n C j hjm k hjg true hgmid
  have hA : A.2.length ≤ pre.length := by
    simpa [A] using elim_len n pre (initStats n true, [])
  have hC : C.2.length ≤ B.2.length + mid.length := elim_len n mid B
  have hloop : elim n (pre ++ g :: (mid ++ j :: tail)) (initStats n true, [])
      = elim n tail E := by
    rw [elim_append, elim_cons, elim_append, elim_cons]
  have htotal : (pre ++ g :: (mid ++ j :: tail)).length =
      pre.length + mid.length + tail.length + 2 := by simp; omega
  have hJlive : ∀ b, E.1.getD q (Sum.inl false) ≠ Sum.inl b := by
    intro b hbstat
    have hlast : ∃ z ∈ tail, q ∈ z.inputs := by
      by_contra hno
      have hnoO : ¬ (o = n ∨ o = k ∨ o = q) := by
        intro ho
        rcases ho with hr | hr | hr
        · apply hout true true
          rw [hr, elim_getD n n _ _ _ (by simp [initStats])]
          exact initStats_last n true
        · apply hout true true
          rw [hloop, hr, elim_getD n k _ tail _ (by omega)]
          change (C.1 ++ [_]).getD k (Sum.inl false) = Sum.inl true
          rw [getD_snoc_ne _ _ _ _ (by omega)]
          exact hgmid
        · apply hout true b
          rw [hloop, hr, elim_getD n q _ tail _ (by omega)]
          exact hbstat
      let S := suppsFrom pre (inputSupps (n + 1))
      let W := S ++ [gateSupp S g]
      let V := suppsFrom mid W
      have hSlen : S.length = k := by simp [S, k, length_suppsFrom, inputSupps]
      have hVlen : V.length = q := by simp [V, W, hSlen, q, length_suppsFrom]
      have hS : ∀ l, l ≠ n → Fin.last n ∉ S.getD l ∅ :=
        supp_noread n pre _ hnPre (inputSupps_noread n)
      have hW : ∀ l, ¬ (l = n ∨ l = k) → Fin.last n ∉ W.getD l ∅ := by
        simpa only [W, hSlen] using support_extend (fun l => l = n) S g hS
      have hVm : ∀ l, ¬ (l = n ∨ l = k) → Fin.last n ∉ V.getD l ∅ := by
        apply supp_noreadD n (fun l => l = n ∨ l = k) mid W _ hW
        intro z hz i hi hd
        rcases hd with rfl | rfl
        · exact hnPost z (List.mem_append_left _ hz) hi
        · exact hkMid z hz hi
      have hV : ∀ l, ¬ (l = n ∨ l = k ∨ l = q) →
          Fin.last n ∉ (V ++ [gateSupp V j]).getD l ∅ := by
        intro l hl
        apply support_extend (fun l => l = n ∨ l = k) V j hVm
        rw [hVlen]
        tauto
      have eq : suppsFrom (pre ++ g :: (mid ++ j :: tail)) (inputSupps (n + 1))
          = suppsFrom tail (V ++ [gateSupp V j]) := by
        rw [suppsFrom_append]
        change suppsFrom (mid ++ j :: tail) W = _
        rw [suppsFrom_append]
        rfl
      rw [eq] at hdep
      exact supp_noreadD n (fun l => l = n ∨ l = k ∨ l = q) tail _ (by
        intro z hz i hi hd
        rcases hd with rfl | rfl | rfl
        · exact hnPost z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)) hi
        · exact hkTail z hz hi
        · exact hno ⟨z, hz, hi⟩) hV o hnoO hdep
    have hdrop := elim_len_lt n q tail E htail (by omega) ⟨b, hbstat⟩ hlast
    rw [hloop, htotal] at htrue
    omega
  have hjop : j.op = GateOp.and := by
    by_contra hnot
    have hjconst : ∃ b, E.1.getD q (Sum.inl false) = Sum.inl b := by
      have el : E.1.getD q (Sum.inl false)
          = (simplify j.op (n + C.2.length)
            (j.inputs.map fun i => C.1.getD i (Sum.inl false))).2 := by
        rw [← hc]
        exact getD_snoc_eq _ _ _
      rw [el]
      apply simplify_const _ _ _ hjm.1.1 (by simpa using hjm.1.2)
        (fun h => by simpa using hjm.2 h) true
      · exact fun h => False.elim (hnot h)
      · intro _; rfl
      · exact List.mem_map.2 ⟨k, hjg, hgmid⟩
    obtain ⟨b, hbstat⟩ := hjconst
    exact hJlive b hbstat
  have hjDistinct : j.inputs ≠ [k, k] := by
    intro hdup
    apply hJlive true
    rw [← hc]
    change (C.1 ++ [_]).getD C.1.length (Sum.inl false) = Sum.inl true
    rw [getD_snoc_eq]
    simp only [hdup, hjop, List.map_cons, List.map_nil, hgmid, simplify, simpAnd, Bool.and_self]
  have hgDistinct : g.inputs ≠ [n, n] := by
    intro hdup
    let A₀ := elim n pre (initStats n false, [])
    let B₀ := elimStep n A₀ g
    have ha₀ : A₀.1.length = k := by simp [A₀, k, elim_fst_len, initStats]
    have hb₀ : B₀.1.length = k + 1 := by simp [B₀, elimStep, ha₀]
    have hstat₀ : A₀.1.getD n (Sum.inl false) = Sum.inl false := by
      dsimp only [A₀]
      rw [elim_getD n n _ pre _ (by simp [initStats])]
      exact initStats_last n false
    have hg₀ : B₀.1.getD k (Sum.inl false) = Sum.inl false := by
      rw [← ha₀]
      change (A₀.1 ++ [_]).getD A₀.1.length (Sum.inl false) = Sum.inl false
      rw [getD_snoc_eq]
      simp only [hdup, hgop, List.map_cons, List.map_nil, hstat₀, simplify, simpOr, Bool.or_self]
    have hskip := elimStep_none n A₀ g hgm n hng false hstat₀
    have haGate : A₀.2.length ≤ pre.length := by
      simpa [A₀] using elim_len n pre (initStats n false, [])
    have hpost : ∀ z ∈ mid ++ j :: tail, NOk z :=
      fun z hz => hnok z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have hl := elim_len_lt n k (mid ++ j :: tail) B₀ hpost (by omega)
      ⟨false, hg₀⟩ ⟨j, hjp, hjg⟩
    have hpostLen : (mid ++ j :: tail).length = mid.length + tail.length + 1 := by
      simp; omega
    rw [elim_append, elim_cons, htotal] at hfalse
    change pre.length + mid.length + tail.length + 2 ≤
      (elim n (mid ++ j :: tail) B₀).2.length + 1 at hfalse
    change B₀.2.length = A₀.2.length at hskip
    omega
  exact ⟨pre, g, mid, j, tail, rfl, hgop, hng, hjop, hjg, hpren, hpostn, hkm, hkt,
    hgDistinct, hjDistinct⟩

end Meta110484Elimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Shape109931

open Meta110484Elimination

def target (x : Fin 7 → Bool) : Bool :=
  (18446744073691656192 * 2 ^ 64 + 18428993557990735872 : ℕ).testBit (tableIndex x)

def low (x : Fin 6 → Bool) : Bool := (18446720713260793856 : ℕ).testBit (tableIndex x)

def high (x : Fin 6 → Bool) : Bool := (18446743803004977152 : ℕ).testBit (tableIndex x)

def inputOrder : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

def pivotLast (x : Fin 7 → Bool) : Bool := target (x ∘ inputOrder)

end Shape109931

namespace Shape109931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Meta110484Elimination

theorem locate {α : Type} {xs : List α} {a : α} (ha : a ∈ xs) :
    ∃ p : ℕ, xs[p]? = some a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with e | h
    · exact ⟨0, by simp [e]⟩
    · obtain ⟨p, hp⟩ := ih h
      exact ⟨p + 1, by simpa using hp⟩

private theorem cleanFan {m : ℕ} {g : Gate} (h : BatchElim.CleanG m g) :
    Ok g ∧ normGate g = g := by
  rcases h with ⟨hop, w, _, hin⟩ | ⟨hop, a, b, _, _, hin⟩
  · refine ⟨⟨by simp [hop], by simp [hin]⟩, ?_⟩
    cases g with
    | mk op ins =>
      simp only [Gate.op, Gate.inputs] at hop hin
      subst op
      rw [hin]
      rfl
  · rcases hop with hop | hop <;>
      exact ⟨⟨by simp [hop], by simp [hin]⟩, by simp [normGate, hop]⟩

private theorem otherReader {m r : ℕ} {g : Gate} (h : BatchElim.CleanG m g)
    (hbin : g.op ≠ GateOp.not) (hr : r ∈ g.inputs) (hdup : g.inputs ≠ [r, r]) :
    ∃ v, v < m ∧ v ≠ r ∧ (g.inputs = [r, v] ∨ g.inputs = [v, r]) := by
  rcases h with ⟨hop, _, _, _⟩ | ⟨_, a, b, ha, hb, hin⟩
  · exact False.elim (hbin hop)
  rw [hin] at hr hdup
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨b, hb, fun e => hdup (by rw [e]), Or.inl hin⟩
  · exact ⟨a, ha, fun e => hdup (by rw [e]), Or.inr hin⟩

def Chain (gs : List Gate) (output : ℕ) : Prop :=
  ∃ pre g mid j tail h k, gs = pre ++ g :: (mid ++ j :: tail) ∧
    g.op = GateOp.or ∧ (g.inputs = [6, h] ∨ g.inputs = [h, 6]) ∧
    h < 7 + pre.length ∧ h ≠ 6 ∧
    j.op = GateOp.and ∧
    (j.inputs = [7 + pre.length, k] ∨ j.inputs = [k, 7 + pre.length]) ∧
    k < 8 + pre.length + mid.length ∧ k ≠ 6 ∧ k ≠ 7 + pre.length ∧
    readerCount 6 pre = 0 ∧ readerCount 6 (mid ++ j :: tail) = 0 ∧
    readerCount (7 + pre.length) mid = 0 ∧ readerCount (7 + pre.length) tail = 0 ∧
    output ≠ 6 ∧ output ≠ 7 + pre.length

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_chain
    (hLow : ∀ t, HasCircuitSize 6 low t → 10 ≤ t)
    (hHigh : ∀ t, HasCircuitSize 6 high t → 9 ≤ t)
    (h : HasCircuitSize 7 target 11) :
    ∃ gs o, BatchElim.CleanL 7 gs ∧ gs.length ≤ 11 ∧ o < 7 + gs.length ∧
      (∀ x : Fin 7 → Bool, BatchElim.val gs 7 o x = pivotLast x) ∧ Chain gs o := by
  let bits {n : ℕ} (r : ℕ) (i : Fin n) : Bool := r.testBit i.val
  have hdep : ∃ x : Fin 7 → Bool,
      pivotLast (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ pivotLast x :=
    ⟨bits 40, by decide +kernel⟩
  have hnc : ∃ x y : Fin 7 → Bool, pivotLast x ≠ pivotLast y :=
    ⟨bits 0, bits 22, by decide +kernel⟩
  have varies : ∀ b : Bool, ∃ x y : Fin 6 → Bool, pivotLast (Fin.snoc x b) ≠ pivotLast (Fin.snoc y b) := by
    intro b
    refine ⟨bits 0, bits 22, ?_⟩
    cases b <;> decide +kernel
  have sameLow : (fun x : Fin 6 → Bool => pivotLast (Fin.snoc x false)) = low :=
    funext (by decide +kernel)
  have sameHigh : (fun x : Fin 6 → Bool => pivotLast (Fin.snoc x true)) = high :=
    funext (by decide +kernel)
  obtain ⟨gs, o, hcl, hs, ho, hv⟩ :=
    BatchElim.exists_clean 7 pivotLast 11 hnc (relabel_size inputOrder target 11 h)
  let C : Circuit := ⟨gs, o⟩
  have props : ∀ g ∈ gs, Ok g ∧ normGate g = g := by
    intro g hg
    obtain ⟨p, hp⟩ := locate hg
    exact cleanFan (hcl p g hp)
  have hok : FanInTwo C := fun g hg => (props g hg).1
  have hnorm : gs.map normGate = gs := by
    calc
      gs.map normGate = gs.map id := List.map_congr_left (fun g hg => (props g hg).2)
      _ = gs := List.map_id _
  have lowCost : ∀ t, HasCircuitSize 6 (fun x : Fin 6 → Bool => pivotLast (Fin.snoc x false)) t →
      11 ≤ t + 1 := by
    intro t ht
    rw [sameLow] at ht
    have := hLow t ht
    omega
  have highCost : ∀ t, HasCircuitSize 6 (fun x : Fin 6 → Bool => pivotLast (Fin.snoc x true)) t →
      11 ≤ t + 2 := by
    intro t ht
    rw [sameHigh] at ht
    have := hHigh t ht
    omega
  have info := normalized_cofactor_limits 6 11 pivotLast C hok hs hv hdep varies lowCost highCost
  dsimp only [C] at info
  rw [hnorm] at info
  obtain ⟨hN, hD, hO, h0, h1⟩ := info
  obtain ⟨pre, g, mid, j, tail, rfl, hgop, hNg, hjop, hGj,
      hnpre, hnpost, hGmid, hGtail, hdg, hdj⟩ :=
    pivot_reader_and 6 _ hN o hD hO h0 h1
  have hgAt : (pre ++ g :: (mid ++ j :: tail))[pre.length]? = some g := by simp
  have hjAt : (pre ++ g :: (mid ++ j :: tail))[pre.length + 1 + mid.length]? = some j := by
    rw [List.getElem?_append_right (by omega)]
    rw [show pre.length + 1 + mid.length - pre.length = mid.length + 1 by omega]
    simp
  obtain ⟨h, hh, hhN, hArgs⟩ := otherReader (hcl _ g hgAt)
    (by rw [hgop]; intro e; cases e) hNg hdg
  obtain ⟨k, hk, hkG, kArgs⟩ := otherReader (hcl _ j hjAt)
    (by rw [hjop]; intro e; cases e) hGj hdj
  have hkN : k ≠ 6 := by
    intro he
    apply reader_none hnpost j (List.mem_append_right _ List.mem_cons_self)
    rcases kArgs with eq | eq <;> simp [eq, he]
  have hoN : o ≠ 6 := by
    intro he
    apply hO true true
    rw [he, elim_getD 6 6 _ _ _ (by simp [initStats])]
    exact initStats_last 6 true
  have hoG : o ≠ 7 + pre.length := by
    intro he
    let A := elim 6 pre (initStats 6 true, [])
    let B := elimStep 6 A g
    have ha : A.1.length = 7 + pre.length := by simp [A, elim_fst_len, initStats]
    have hb : B.1.length = 7 + pre.length + 1 := by simp [B, elimStep, ha]
    have hstat : A.1.getD 6 (Sum.inl false) = Sum.inl true := by
      dsimp only [A]
      rw [elim_getD 6 6 _ pre _ (by simp [initStats])]
      exact initStats_last 6 true
    have hgb : B.1.getD (7 + pre.length) (Sum.inl false) = Sum.inl true := by
      rw [← ha]
      exact reader_or_true 6 A g (hN g (List.mem_append_right _ List.mem_cons_self))
        hgop 6 hNg hstat
    apply hO true true
    rw [he, elim_append, elim_cons]
    change (elim 6 (mid ++ j :: tail) B).1.getD (7 + pre.length) (Sum.inl false) = Sum.inl true
    rw [elim_getD 6 _ _ _ _ (by omega)]
    exact hgb
  exact ⟨_, o, hcl, hs, ho, hv, pre, g, mid, j, tail, h, k, rfl, hgop, hArgs,
    by omega, hhN, hjop, kArgs, by omega, hkN, hkG, hnpre, hnpost, hGmid, hGtail, hoN, hoG⟩

end Shape109931

namespace Pivot109931

abbrev Word := Nat × Nat

def mask : Nat := 2 ^ 64 - 1

def goal : Word := (18446720713260793856, 18446743803004977152)

def inputWords : List Word :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000].map fun x => (x, x)

def kept {α : Type} (save : Bool) (a : α) (ws : List α) : List α :=
  if save then a :: ws else ws

def unary (m : Nat) (a : Word) : Word := (a.1 ^^^ m, a.2 ^^^ m)

def binary (conj : Bool) (a b : Word) : Word :=
  if conj then (a.1 &&& b.1, a.2 &&& b.2) else (a.1 ||| b.1, a.2 ||| b.2)

def mix (h k : Word) : Word := (h.1 &&& k.1, k.2)

def Novel (m : Nat) (y : Word) (fuel : Nat) (pending special : Bool)
    (stock : List Word) (result : Word) : Prop :=
  result.1 ≠ 0 ∧ result.1 ≠ m ∧
  (∀ w ∈ stock, result.1 ≠ w.1) ∧
  (special = false →
    result.2 ≠ 0 ∧ result.2 ≠ m ∧ ∀ w ∈ stock, result.2 ≠ w.2) ∧
  (result.1 = y.1 → 10 ≤ 11 - fuel - (!pending).toNat) ∧
  (result.2 = y.2 → 9 ≤ 11 - fuel - 2 * (!pending).toNat)

def PivotRows (y h k : Word) : Prop :=
  h.1 &&& (y.1 ^^^ y.2) = 0 ∧ k.1 &&& (y.1 ^^^ y.2) = y.1 ^^^ y.2

inductive MacroRun (m : Nat) (y : Word) : Nat → Bool → List Word → Prop
  | done : MacroRun m y 0 false [y]
  | perm {t pending xs ys} : xs.Perm ys → MacroRun m y t pending xs → MacroRun m y t pending ys
  | one {t pending a r} (save : Bool) :
      Novel m y t pending false (a :: r) (unary m a) →
      MacroRun m y t pending (unary m a :: kept save a r) →
      MacroRun m y (t + 1) pending (a :: r)
  | two {t pending a b r} (conj ka kb : Bool) :
      Novel m y t pending false (a :: b :: r) (binary conj a b) →
      MacroRun m y t pending (binary conj a b :: kept ka a (kept kb b r)) →
      MacroRun m y (t + 1) pending (a :: b :: r)
  | pivot {t h k r} (kh kk : Bool) :
      PivotRows y h k →
      Novel m y t false true (h :: k :: r) (mix h k) →
      MacroRun m y t false (mix h k :: kept kh h (kept kk k r)) →
      MacroRun m y (t + 2) true (h :: k :: r)

end Pivot109931

namespace Pivot109931

open PEqualNP.CircuitLowerBounds

def unaryOrCopy (m : Nat) (neg : Bool) (a : Word) : Word :=
  if neg then unary m a else a

inductive BareRun (m : Nat) (y : Word) : Nat → Bool → List Word → Prop
  | done : BareRun m y 0 false [y]
  | perm {t pending xs ys} : xs.Perm ys → BareRun m y t pending xs → BareRun m y t pending ys
  | one {t pending a r} (neg save : Bool) :
      BareRun m y t pending (unaryOrCopy m neg a :: kept save a r) →
      BareRun m y (t + 1) pending (a :: r)
  | two {t pending a b r} (conj ka kb : Bool) :
      BareRun m y t pending (binary conj a b :: kept ka a (kept kb b r)) →
      BareRun m y (t + 1) pending (a :: b :: r)
  | pivot {t h k r} (kh kk : Bool) :
      BareRun m y t false (mix h k :: kept kh h (kept kk k r)) →
      BareRun m y (t + 2) true (h :: k :: r)

theorem map_kept {α β : Type} (f : α → β) (save : Bool) (a : α) (ws : List α) :
    (kept save a ws).map f = kept save (f a) (ws.map f) := by
  cases save <;> rfl

open Classical BatchElim in
theorem regular_value (n : Nat) (gs : List Gate) (w : Nat → Word) (m : Nat)
    (p : Nat) (g : Gate)
    (hid : gs[p]? = some g) (h : CleanL n gs)
    (hNot : ∀ a, g.inputs = [a] → g.op = GateOp.not → w (n + p) = unary m (w a))
    (hBin : ∀ a b, g.inputs = [a, b] → (g.op = GateOp.and ∨ g.op = GateOp.or) →
      w (n + p) = binary (decide (g.op = GateOp.and)) (w a) (w b)) :
    (∃ a neg, (∀ v, v ∈ g.inputs ↔ v = a) ∧ w (n + p) = unaryOrCopy m neg (w a)) ∨
    (∃ a b, a ≠ b ∧ g.inputs = [a, b] ∧
      w (n + p) = binary (decide (g.op = GateOp.and)) (w a) (w b)) := by
  rcases h p g hid with ⟨op, a, _, ins⟩ | ⟨op, a, b, _, _, ins⟩
  · exact Or.inl ⟨a, true, by simp [ins], hNot a ins op⟩
  · by_cases eq : a = b
    · subst b
      refine Or.inl ⟨a, false, by simp [ins], ?_⟩
      rw [hBin a a ins op]
      rcases op with op | op <;> simp [binary, unaryOrCopy, op]
    · exact Or.inr ⟨a, b, eq, ins, hBin a b ins op⟩

open Classical BatchElim in
theorem unary_perms (n : Nat) (gs : List Gate) (o p : Nat) (g : Gate) (j : Nat)
    (hcl : CleanL n gs) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p))
    (hmem : ∀ a, a ∈ g.inputs ↔ a = j) :
    (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) ∧
    (liveList gs n o (p + 1)).Perm
      ((n + p) :: BatchElim.kept (decide (Live n gs o (p + 1) j)) j
        ((liveList gs n o p).erase j)) := by
  have hstep := live_succ_reach n gs o hcl p g hg hr
  have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
    (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
  have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
    Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
  have hnd0 := nodup_liveList gs n o p
  have hj := hin j ((hmem j).2 rfl)
  have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
    List.perm_cons_erase hj
  have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
  have hp2 : (liveList gs n o (p + 1)).Perm
      ((n + p) :: BatchElim.kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
    refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
    · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
      rw [mem_kept]
      rintro (⟨_, h⟩ | h)
      · exact hnew j hj h.symm
      · exact hnew _ (List.mem_of_mem_erase h) rfl
    · intro a
      rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · by_cases haj : a = j
          · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
          · exact Or.inr (Or.inr ⟨haj, h1⟩)
      · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hj, fun _ => h1⟩
        · exact Or.inr ⟨h2, fun h => absurd h h1⟩
  exact ⟨hp1, hp2⟩

open Classical BatchElim in
theorem binary_perms (n : Nat) (gs : List Gate) (o p : Nat) (g : Gate) (j k : Nat)
    (hcl : CleanL n gs) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p))
    (hinp : g.inputs = [j, k]) (hjk : j ≠ k) :
    (liveList gs n o p).Perm (j :: k :: ((liveList gs n o p).erase j).erase k) ∧
    (liveList gs n o (p + 1)).Perm
      ((n + p) :: BatchElim.kept (decide (Live n gs o (p + 1) j)) j
        (BatchElim.kept (decide (Live n gs o (p + 1) k)) k
          (((liveList gs n o p).erase j).erase k))) := by
  have hstep := live_succ_reach n gs o hcl p g hg hr
  have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
    (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
  have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
    Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
  have hnd0 := nodup_liveList gs n o p
  have hjm := hin j (by simp [hinp])
  have hkm := hin k (by simp [hinp])
  have hke : k ∈ (liveList gs n o p).erase j :=
    (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
  have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
  have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
  have hp1 : (liveList gs n o p).Perm
      (j :: k :: ((liveList gs n o p).erase j).erase k) :=
    (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
  have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
      a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
    intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
  have hp2 : (liveList gs n o (p + 1)).Perm
      ((n + p) :: BatchElim.kept (decide (Live n gs o (p + 1) j)) j
        (BatchElim.kept (decide (Live n gs o (p + 1) k)) k
          (((liveList gs n o p).erase j).erase k))) := by
    refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
    · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
      · rw [mem_kept, mem_kept]
        rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
        · exact hnew j hjm h.symm
        · exact hnew k hkm h.symm
        · exact hnew _ ((hmr _).1 h).2.2 rfl
      · rw [hmr]; simp
      · rw [mem_kept, hmr]
        rintro (⟨_, h⟩ | h)
        · exact hjk h
        · exact h.2.1 rfl
    · intro a
      rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
      simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · by_cases haj : a = j
          · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
          · by_cases hak : a = k
            · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
      · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hjm, fun _ => h1⟩
        · exact Or.inr ⟨hkm, fun _ => h1⟩
        · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
  exact ⟨hp1, hp2⟩

open Classical BatchElim in
theorem pivotLive (m n : Nat) (gs : List Gate) (o skip special : Nat) (w : Nat → Word)
    (clean : CleanL n gs) (out : o < n + gs.length)
    (hsOrder : skip < special) (hsBound : special < gs.length)
    (skipDead : ¬ Reach n gs o (n + skip)) (specialLive : Reach n gs o (n + special))
    (hNot : ∀ p g a, gs[p]? = some g → p ≠ special → g.inputs = [a] → g.op = GateOp.not →
      w (n + p) = unary m (w a))
    (hBin : ∀ p g a b, gs[p]? = some g → p ≠ skip → p ≠ special → g.inputs = [a, b] →
      (g.op = GateOp.and ∨ g.op = GateOp.or) →
      w (n + p) = binary (decide (g.op = GateOp.and)) (w a) (w b))
    (hPivot : ∀ g, gs[special]? = some g →
      ∃ h k, h ≠ k ∧ g.inputs = [h, k] ∧ w (n + special) = mix (w h) (w k)) :
    ∀ d p, p + d = gs.length →
      ∃ fuel : Nat, fuel + (if p ≤ skip then 1 else 0) ≤ d + (if p ≤ special then 1 else 0) ∧
        BareRun m (w o) fuel (decide (p ≤ special)) ((liveList gs n o p).map w) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    have hpS : ¬ p ≤ special := by omega
    have hpG : ¬ p ≤ skip := by omega
    exact ⟨0, by simp [hpS, hpG], by simpa [hpS] using BareRun.perm (hperm.map w) BareRun.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨f, hf, tail⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hpSkip : p ≠ skip := by
        intro h
        apply skipDead
        simpa [h] using hr
      by_cases hpSpecial : p = special
      · subst p
        obtain ⟨j, k, hjk, hinp, hval⟩ := hPivot g hg
        obtain ⟨first, second⟩ := binary_perms n gs o special g j k clean hg hr hinp hjk
        have after : ¬ special + 1 ≤ special := by omega
        have hs1 : ¬ special + 1 ≤ skip := by omega
        have hs0 : ¬ special ≤ skip := by omega
        simp only [after, hs1, ite_false, Nat.add_zero, decide_false] at hf tail
        have following := BareRun.perm (second.map w) tail
        rw [List.map_cons, show BatchElim.kept = @kept Nat from rfl, map_kept, map_kept, hval] at following
        refine ⟨f + 2, ?_, ?_⟩
        · simp only [hs0, ite_false, le_refl, ite_true, Nat.add_zero]
          omega
        · simpa only [le_refl, decide_true] using
            BareRun.perm (first.map w).symm (BareRun.pivot _ _ following)
      · have shiftSpecial : p + 1 ≤ special ↔ p ≤ special := by omega
        have shiftSkip : p + 1 ≤ skip ↔ p ≤ skip := by omega
        simp only [shiftSkip, shiftSpecial] at hf
        simp only [shiftSpecial] at tail
        refine ⟨f + 1, by omega, ?_⟩
        rcases regular_value n gs w m p g hg clean (hNot p g · hg hpSpecial)
          (hBin p g · · hg hpSkip hpSpecial) with
          ⟨j, neg, hmem, hval⟩ | ⟨j, k, hjk, hinp, hval⟩
        · obtain ⟨first, second⟩ := unary_perms n gs o p g j clean hg hr hmem
          have following := BareRun.perm (second.map w) tail
          rw [List.map_cons, show BatchElim.kept = @kept Nat from rfl, map_kept, hval] at following
          exact BareRun.perm (first.map w).symm (BareRun.one _ _ following)
        · obtain ⟨first, second⟩ := binary_perms n gs o p g j k clean hg hr hinp hjk
          have following := BareRun.perm (second.map w) tail
          rw [List.map_cons, show BatchElim.kept = @kept Nat from rfl, map_kept, map_kept, hval] at following
          exact BareRun.perm (first.map w).symm (BareRun.two _ _ _ following)
    · have hpSpecial : p ≠ special := by
        intro h
        apply hr
        simpa [h] using specialLive
      have shiftSpecial : p + 1 ≤ special ↔ p ≤ special := by omega
      simp only [shiftSpecial] at hf tail
      have same : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      refine ⟨f, ?_, BareRun.perm (same.map w) tail⟩
      have diff : (if p ≤ skip then 1 else 0) ≤ (if p + 1 ≤ skip then 1 else 0) + 1 := by
        split <;> split <;> omega
      omega

end Pivot109931

namespace Pivot109931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity BatchElim

def wirePair (gs : List Gate) (wire : ℕ) : Word :=
  (encL (fun x : Fin 6 → Bool => val gs 7 wire (Fin.snoc x false)) (List.range 64),
   encL (fun x : Fin 6 → Bool => val gs 7 wire (Fin.snoc x true)) (List.range 64))

private theorem input_pair (gs : List Gate) (i : Fin 6) :
    wirePair gs i.val =
      (encL (fun x : Fin 6 → Bool => x i) (List.range 64),
       encL (fun x : Fin 6 → Bool => x i) (List.range 64)) := by
  have e (b : Bool) : (fun x : Fin 6 → Bool => val gs 7 i.val (Fin.snoc x b)) =
      (fun x : Fin 6 → Bool => x i) := by
    funext x
    change val gs 7 i.castSucc.val (Fin.snoc x b) = x i
    rw [val_input] <;> simp
  simp only [wirePair, e]

private theorem pivot_input (gs : List Gate) (x : Fin 6 → Bool) (b : Bool) :
    val gs 7 6 (Fin.snoc x b) = b := by
  change val gs 7 (Fin.last 6).val (Fin.snoc x b) = b
  rw [val_input]
  change Fin.snoc (α := fun _ : Fin 7 => Bool) x b (Fin.last 6) = b
  simp only [Fin.snoc_last]

private theorem input_bank (gs : List Gate) :
    (List.range 6).map (wirePair gs) = inputWords := by
  let enc (i : ℕ) : ℕ :=
    encL (fun x : Fin 6 → Bool => x ⟨i % 6, Nat.mod_lt _ (by decide)⟩) (List.range 64)
  calc
    (List.range 6).map (wirePair gs) = (List.range 6).map (fun i => (enc i, enc i)) := by
      apply List.map_congr_left
      intro i hi
      have hl := List.mem_range.1 hi
      simpa [enc, Nat.mod_eq_of_lt hl] using input_pair gs ⟨i, hl⟩
    _ = inputWords := by decide +kernel

private theorem word_not (gs : List Gate) (p : ℕ) (g : Gate) (a : ℕ)
    (hcl : CleanL 7 gs) (hget : gs[p]? = some g)
    (hin : g.inputs = [a]) (hop : g.op = GateOp.not) :
    wirePair gs (7 + p) = unary mask (wirePair gs a) := by
  have hv (b : Bool) :
      (fun x : Fin 6 → Bool => val gs 7 (7 + p) (Fin.snoc x b)) =
      invF (fun x : Fin 6 → Bool => val gs 7 a (Fin.snoc x b)) := by
    funext x
    rw [val_gate 7 gs p g hget (cleanG_lt (hcl p g hget)), hin, hop]
    simp [GateOp.eval]
  simp only [wirePair, unary, hv, encL_inv]
  rfl

open Classical in
private theorem word_binary (gs : List Gate) (p : ℕ) (g : Gate) (a b : ℕ)
    (hcl : CleanL 7 gs) (hget : gs[p]? = some g)
    (hin : g.inputs = [a, b]) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) :
    wirePair gs (7 + p) = binary (decide (g.op = GateOp.and)) (wirePair gs a) (wirePair gs b) := by
  have hv (c : Bool) :
      (fun x : Fin 6 → Bool => val gs 7 (7 + p) (Fin.snoc x c)) =
        if g.op = GateOp.and then
          meetF (fun x : Fin 6 → Bool => val gs 7 a (Fin.snoc x c))
            (fun x : Fin 6 → Bool => val gs 7 b (Fin.snoc x c))
        else
          joinF (fun x : Fin 6 → Bool => val gs 7 a (Fin.snoc x c))
            (fun x : Fin 6 → Bool => val gs 7 b (Fin.snoc x c)) := by
    funext x
    rw [val_gate 7 gs p g hget (cleanG_lt (hcl p g hget)), hin]
    rcases hop with h | h <;> simp [h, GateOp.eval]
  rcases hop with h | h <;>
    simp [wirePair, binary, hv, h, encL_and, encL_or]

private theorem no_reach_of_unread (gs : List Gate) (o k : ℕ) (ho : o ≠ k)
    (h : ∀ g ∈ gs, k ∉ g.inputs) : ¬ Reach 7 gs o k := by
  intro hr
  rcases reach_cases hr with he | ⟨p, g, hg, hget, _⟩
  · exact ho he.symm
  · exact h g (List.mem_of_getElem? hg) hget

private theorem early_in_piece (pre mid tail : List Gate) (g j z : Gate) (p : ℕ)
    (hp : (pre ++ g :: (mid ++ j :: tail))[p]? = some z)
    (hpg : p ≠ pre.length) (hpj : p ≠ pre.length + 1 + mid.length) :
    z ∈ pre ∨ z ∈ mid ∨ z ∈ tail := by
  by_cases hpre : p < pre.length
  · rw [List.getElem?_append_left hpre] at hp
    exact Or.inl (List.mem_of_getElem? hp)
  · rw [List.getElem?_append_right (by omega)] at hp
    have he : p - pre.length = (p - (pre.length + 1)) + 1 := by omega
    rw [he, List.getElem?_cons_succ] at hp
    by_cases hmid : p - (pre.length + 1) < mid.length
    · rw [List.getElem?_append_left hmid] at hp
      exact Or.inr (Or.inl (List.mem_of_getElem? hp))
    · rw [List.getElem?_append_right (by omega)] at hp
      have he' : p - (pre.length + 1) - mid.length =
          (p - (pre.length + 1 + mid.length + 1)) + 1 := by omega
      rw [he', List.getElem?_cons_succ] at hp
      exact Or.inr (Or.inr (List.mem_of_getElem? hp))

open Classical in
theorem clean_to_bare
    (gs : List Gate) (o : ℕ) (hc : CleanL 7 gs) (ho : o < 7 + gs.length)
    (chain : Shape109931.Chain gs o)
    (different : (wirePair gs o).1 ≠ (wirePair gs o).2) :
    ∃ fuel bank, fuel ≤ gs.length ∧ bank.Sublist inputWords ∧
      BareRun mask (wirePair gs o) fuel true bank := by
  obtain ⟨pre, g, mid, j, tail, h, k, rfl, hgOp, hgIns, hh, hhN,
    hjOp, hjIns, hk, hkN, hkG, hnPre, hnPost, hgMid, hgTail, hoN, hoG⟩ := chain
  let gs := pre ++ g :: (mid ++ j :: tail)
  let p := pre.length
  let q := pre.length + 1 + mid.length
  let skip : Gate := ⟨GateOp.and, [0, 0]⟩
  let fused : Gate := ⟨GateOp.and, [h, k]⟩
  let tape := (gs.set p skip).set q fused
  let w := wirePair gs
  have hlen : tape.length = gs.length := by simp [tape]
  have hpq : p < q := by simp [p, q]; omega
  have hqL : q < gs.length := by simp [q, gs]; omega
  have hpL : p < gs.length := by omega
  have gOld : gs[p]? = some g := by simp [gs, p]
  have jOld : gs[q]? = some j := by
    dsimp only [gs, q]
    rw [List.getElem?_append_right (by omega)]
    rw [show pre.length + 1 + mid.length - pre.length = mid.length + 1 by omega]
    simp
  have skipAt : tape[p]? = some skip := by
    simp [tape, Nat.ne_of_gt hpq, List.getElem?_set_self hpL]
  have fusedAt : tape[q]? = some fused := by
    apply List.getElem?_set_self
    simpa using hqL
  have oldAt (i : ℕ) (hip : i ≠ p) (hiq : i ≠ q) : tape[i]? = gs[i]? := by
    simp [tape, hip.symm, hiq.symm]
  have hclean : CleanL 7 tape := by
    intro i z hz
    by_cases hip : i = p
    · subst i
      rw [skipAt] at hz
      cases hz
      exact Or.inr ⟨Or.inl rfl, 0, 0, by omega, by omega, rfl⟩
    by_cases hiq : i = q
    · subst i
      rw [fusedAt] at hz
      cases hz
      exact Or.inr ⟨Or.inl rfl, h, k, by omega, by omega, rfl⟩
    rw [oldAt i hip hiq] at hz
    exact hc i z hz
  have avoid : ∀ z ∈ tape, 6 ∉ z.inputs ∧ 7 + p ∉ z.inputs := by
    intro z hz
    obtain ⟨i, hi⟩ := Shape109931.locate hz
    by_cases hip : i = p
    · subst i
      rw [skipAt] at hi
      cases hi
      simp [skip, p]
    by_cases hiq : i = q
    · subst i
      rw [fusedAt] at hi
      cases hi
      have hhP : h ≠ 7 + p := by omega
      exact ⟨by simp [fused, Ne.symm hhN, Ne.symm hkN],
        by simp [fused, Ne.symm hhP]; exact Ne.symm hkG⟩
    rw [oldAt i hip hiq] at hi
    rcases early_in_piece pre mid tail g j z i hi hip hiq with hz | hz | hz
    · refine ⟨Meta110484Elimination.reader_none hnPre z hz, ?_⟩
      intro hread
      obtain ⟨t, ht⟩ := Shape109931.locate hz
      have htl := (List.getElem?_eq_some_iff.1 ht).1
      have hz' : gs[t]? = some z := by
        dsimp only [gs]
        rw [List.getElem?_append_left htl]
        exact ht
      have := cleanG_lt (hc t z hz') _ hread
      omega
    · exact ⟨Meta110484Elimination.reader_none hnPost z (List.mem_append_left _ hz),
        Meta110484Elimination.reader_none hgMid z hz⟩
    · exact ⟨Meta110484Elimination.reader_none hnPost z
        (List.mem_append_right _ (List.mem_cons_of_mem _ hz)), Meta110484Elimination.reader_none hgTail z hz⟩
  have skipDead := no_reach_of_unread tape o (7 + p) hoG (fun z hz => (avoid z hz).2)
  have inputDead := no_reach_of_unread tape o 6 hoN (fun z hz => (avoid z hz).1)
  have hNot (i : ℕ) (z : Gate) (a : ℕ) (hz : tape[i]? = some z) (hiq : i ≠ q)
      (hin : z.inputs = [a]) (hop : z.op = GateOp.not) :
      w (7 + i) = unary mask (w a) := by
    by_cases hip : i = p
    · subst i
      rw [skipAt] at hz
      cases hz
      cases hop
    rw [oldAt i hip hiq] at hz
    exact word_not gs i z a hc hz hin hop
  have hBin (i : ℕ) (z : Gate) (a b : ℕ) (hz : tape[i]? = some z) (hip : i ≠ p) (hiq : i ≠ q)
      (hin : z.inputs = [a, b]) (hop : z.op = GateOp.and ∨ z.op = GateOp.or) :
      w (7 + i) = binary (decide (z.op = GateOp.and)) (w a) (w b) := by
    rw [oldAt i hip hiq] at hz
    exact word_binary gs i z a b hc hz hin hop
  have mixVal : w (7 + q) = mix (w h) (w k) := by
    have evalG (x : Fin 6 → Bool) (b : Bool) :
        val gs 7 (7 + p) (Fin.snoc x b) = (b || val gs 7 h (Fin.snoc x b)) := by
      rw [val_gate 7 gs p g gOld (cleanG_lt (hc p g gOld)), hgOp]
      rcases hgIns with he | he <;> simp [he, GateOp.eval, pivot_input, Bool.or_comm]
    have evalJ (x : Fin 6 → Bool) (b : Bool) :
        val gs 7 (7 + q) (Fin.snoc x b) =
          ((b || val gs 7 h (Fin.snoc x b)) && val gs 7 k (Fin.snoc x b)) := by
      rw [val_gate 7 gs q j jOld (cleanG_lt (hc q j jOld)), hjOp]
      rcases hjIns with he | he <;> simp [he, GateOp.eval, evalG, p, Bool.and_comm]
    have elo : (fun x : Fin 6 → Bool => val gs 7 (7 + q) (Fin.snoc x false)) =
        meetF (fun x : Fin 6 → Bool => val gs 7 h (Fin.snoc x false))
          (fun x : Fin 6 → Bool => val gs 7 k (Fin.snoc x false)) := by
      funext x
      simp [evalJ]
    have ehi : (fun x : Fin 6 → Bool => val gs 7 (7 + q) (Fin.snoc x true)) =
        (fun x : Fin 6 → Bool => val gs 7 k (Fin.snoc x true)) := by
      funext x
      simp [evalJ]
    simp only [w, wirePair, mix, elo, ehi, encL_and]
  have outputBound : o < 7 + tape.length := by rw [hlen]; exact ho
  have reachBound (a : ℕ) (ha : Reach 7 tape o a) : a < 7 + tape.length := by
    apply ha (fun x => x < 7 + tape.length) outputBound
    intro i z hi _ r hr
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hrl := cleanG_lt (hclean i z hi) r hr
    omega
  have reachPivot : h ≠ k ∧ Reach 7 tape o (7 + q) := by
    by_contra hno
    have diag : ∀ a, Reach 7 tape o a → (w a).1 = (w a).2 := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        intro hr
        have ha := reachBound a hr
        have han : a ≠ 6 := fun he => inputDead (he ▸ hr)
        by_cases hinput : a < 7
        · have hl : a < 6 := by omega
          change (wirePair gs (⟨a, hl⟩ : Fin 6).val).1 =
            (wirePair gs (⟨a, hl⟩ : Fin 6).val).2
          rw [input_pair]
        · let i := a - 7
          have ei : a = 7 + i := by dsimp [i]; omega
          have hil : i < tape.length := by omega
          have hip : i ≠ p := by
            intro e
            apply skipDead
            rwa [ei, e] at hr
          by_cases hiq : i = q
          · have aq : a = 7 + q := ei.trans (congrArg (7 + ·) hiq)
            have hrq : Reach 7 tape o (7 + q) := aq ▸ hr
            have eq : h = k := by
              by_contra hne
              exact hno ⟨hne, hrq⟩
            have hrk := reach_step fusedAt hrq (show k ∈ fused.inputs from by simp [fused])
            have dk := ih k (by omega) hrk
            rw [aq, mixVal, eq]
            simp [mix, dk]
          have hg : tape[i]? = some tape[i] := List.getElem?_eq_getElem hil
          have hd (v : ℕ) (hv : v ∈ tape[i].inputs) : (w v).1 = (w v).2 := by
            have hbelow := cleanG_lt (hclean i _ hg) v hv
            apply ih v (by omega)
            exact reach_step hg (ei ▸ hr) hv
          rw [ei]
          rcases hclean i _ hg with ⟨hop, u, _, hins⟩ | ⟨hop, u, v, _, _, hins⟩
          · rw [hNot i _ u hg hiq hins hop]
            simp [unary, hd u (by simp [hins])]
          · rw [hBin i _ u v hg hip hiq hins hop]
            have eu := hd u (by simp [hins])
            have ev := hd v (by simp [hins])
            rcases hop with h | h <;> simp [binary, h, eu, ev]
    exact different (diag o (reach_self 7 tape o))
  obtain ⟨fuel, hf, hrun⟩ := pivotLive mask 7 tape o p q w hclean outputBound hpq
    (by omega) skipDead reachPivot.2 hNot hBin
    (fun z hz => by rw [fusedAt] at hz; cases hz; exact ⟨h, k, reachPivot.1, rfl, mixVal⟩)
    tape.length 0 (by simp)
  have noLast : ¬ Live 7 tape o 0 6 := by
    intro yes
    apply inputDead
    rcases yes with he | ⟨i, _, z, hz, hin, hr⟩
    · rw [he]
      exact reach_self 7 tape o
    · exact reach_step hz hr hin
  have sub : (liveList tape 7 o 0).Sublist (List.range 6) := by
    have er : List.range 7 = List.range 6 ++ [6] := by decide
    change ((List.range 7).filter fun i => decide (Live 7 tape o 0 i)).Sublist _
    rw [er, List.filter_append]
    simp only [List.filter_cons, noLast, decide_false, Bool.false_eq_true, ite_false,
      List.filter_nil, List.append_nil]
    exact List.filter_sublist
  have bank : ((liveList tape 7 o 0).map w).Sublist inputWords := by
    rw [← input_bank gs]
    exact sub.map _
  simp only [Nat.zero_le, ite_true, decide_true] at hf hrun
  rw [hlen] at hf
  have fuelBound : fuel ≤ gs.length := by omega
  exact ⟨fuel, _, fuelBound, bank, hrun⟩

end Pivot109931

namespace Pivot109931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity BatchElim

def lookupTable (v : ℕ) (x : Fin 6 → Bool) : Bool :=
  v.testBit (tableIndex x)

def project (hi : Bool) (w : Word) : ℕ := if hi then w.2 else w.1

def Supply (price : ℕ) (bank : List ℕ) : Prop :=
  ∃ gs : List Gate, (∀ g ∈ gs, BatchElim.Ok g) ∧ gs.length ≤ price ∧
    ∀ z ∈ bank, ∃ s : Stat, statValid (6 + gs.length) s ∧
      ∀ x : Fin 6 → Bool, statVal (wiresFrom gs (List.ofFn x)) s = lookupTable z x

theorem Supply.weaken {price cost : ℕ} {bank more : List ℕ} (hs : Supply price bank)
    (hprice : price ≤ cost) (hsub : ∀ x ∈ more, x ∈ bank) : Supply cost more := by
  obtain ⟨gs, ok, size, supplies⟩ := hs
  exact ⟨gs, ok, size.trans hprice, fun x hx => supplies x (hsub x hx)⟩

set_option maxRecDepth 8000 in
theorem lookup_mask (x : Fin 6 → Bool) : lookupTable mask x = true :=
  (show ∀ y : Fin 6 → Bool, lookupTable mask y = true from by decide +kernel) x

theorem Supply.constant {price : ℕ} {bank : List ℕ} (hs : Supply price bank) (v : ℕ)
    (hc : v = 0 ∨ v = mask) : Supply price (v :: bank) := by
  obtain ⟨gs, ok, size, supplied⟩ := hs
  refine ⟨gs, ok, size, ?_⟩
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · rcases hc with rfl | rfl
    · exact ⟨Sum.inl false, trivial, fun x => by simp [statVal, lookupTable]⟩
    · exact ⟨Sum.inl true, trivial, fun x => by simp [statVal, lookup_mask]⟩
  · exact supplied _ hw

open Classical in
theorem Supply.gate {price : ℕ} {bank : List ℕ} (hs : Supply price bank)
    (op : GateOp) (allowed : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (args : List ℕ) (arity : args.length ≤ 2) (ha : ∀ a ∈ args, a ∈ bank) (result : ℕ)
    (sem : ∀ x : Fin 6 → Bool, op.eval (args.map (fun a => lookupTable a x)) = lookupTable result x) :
    Supply (price + 1) (result :: bank) := by
  obtain ⟨gs, hok, hs, hv⟩ := hs
  let status (a : ℕ) : Stat := if hb : a ∈ bank then (hv a hb).choose else Sum.inl false
  have has (a : ℕ) (ha : a ∈ bank) :
      statValid (6 + gs.length) (status a) ∧
        ∀ x : Fin 6 → Bool, statVal (wiresFrom gs (List.ofFn x)) (status a) = lookupTable a x := by
    simp only [status, dite_eq_left ha]
    exact (hv a ha).choose_spec
  let ins := args.map status
  let step := simplify op (6 + gs.length) ins
  have vall : ∀ s ∈ ins, statValid (6 + gs.length) s := by
    intro s h
    obtain ⟨a, ah, rfl⟩ := List.mem_map.1 h
    exact (has a (ha a ah)).1
  have hnew (x : Fin 6 → Bool) :
      statValid (6 + gs.length + step.1.toList.length) step.2 ∧
      statVal (wiresFrom (gs ++ step.1.toList) (List.ofFn x)) step.2 = lookupTable result x := by
    have hlen : (wiresFrom gs (List.ofFn x)).length = 6 + gs.length := by
      simp [length_wiresFrom]
    have hp := simplify_sound op allowed (wiresFrom gs (List.ofFn x)) ins (by simpa [ins] using arity)
      (by simpa only [hlen] using vall)
    rw [hlen] at hp
    have equ : ins.map (statVal (wiresFrom gs (List.ofFn x))) =
        args.map (fun a => lookupTable a x) := by
      simp only [ins, List.map_map]
      apply List.map_congr_left
      intro a hm
      exact (has a (ha a hm)).2 x
    refine ⟨hp.1, ?_⟩
    rw [wiresFrom_append]
    exact hp.2.trans (by rw [equ, sem])
  refine ⟨gs ++ step.1.toList, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hm | hm
    · exact hok g hm
    · exact simplify_ok op (6 + gs.length) ins g (by simpa [step] using hm)
  · have := toList_length_le step.1
    simp only [List.length_append]
    omega
  · intro v hv'
    rcases List.mem_cons.1 hv' with rfl | hv'
    · exact ⟨step.2, by simpa [List.length_append, Nat.add_assoc] using
        (hnew (fun _ => false)).1, fun x => (hnew x).2⟩
    obtain ⟨s, hvalid, hval⟩ := hv v hv'
    refine ⟨s, statValid_mono (by simp) _ hvalid, ?_⟩
    intro x
    obtain ⟨suffix, hprefix, _⟩ := wiresFrom_prefix step.1.toList (wiresFrom gs (List.ofFn x))
    rw [wiresFrom_append, hprefix, statVal_append]
    · exact hval x
    · simpa [length_wiresFrom] using hvalid

theorem Supply.program {cost : ℕ} {w : ℕ} {bank : List ℕ}
    (hs : Supply cost bank) (hm : w ∈ bank)
    (hnc : ∃ x y : Fin 6 → Bool, lookupTable w x ≠ lookupTable w y) :
    HasCircuitSize 6 (lookupTable w) cost := by
  obtain ⟨gs, ok, size, supplied⟩ := hs
  obtain ⟨out, _, hOut⟩ := supplied _ hm
  cases out with
  | inl c =>
    obtain ⟨x, y, hne⟩ := hnc
    exact False.elim (hne ((hOut x).symm.trans (hOut y)))
  | inr j => exact ⟨⟨gs, j⟩, ok, size, hOut⟩

theorem Supply.not {cost : ℕ} {bank : List ℕ} (hs : Supply cost bank) (w : ℕ) (hw : w ∈ bank) :
    Supply (cost + 1) ((w ^^^ mask) :: bank) := by
  apply hs.gate GateOp.not (Or.inr (Or.inr rfl)) [w] (by simp)
  · simpa using hw
  · intro x
    change (!w.testBit (tableIndex x)) = (w ^^^ mask).testBit (tableIndex x)
    rw [Nat.testBit_xor, show mask.testBit (tableIndex x) = true from lookup_mask x]
    simp

theorem Supply.bin {cost : ℕ} {bank : List ℕ} (hs : Supply cost bank) (a b : ℕ)
    (ha : a ∈ bank) (hb : b ∈ bank) (conj : Bool) :
    Supply (cost + 1) ((if conj then a &&& b else a ||| b) :: bank) := by
  cases conj
  · apply hs.gate GateOp.or (Or.inr (Or.inl rfl)) [a, b] (by simp)
    · simp [ha, hb]
    · intro x
      simp [GateOp.eval, lookupTable, Nat.testBit_or]
  · apply hs.gate GateOp.and (Or.inl rfl) [a, b] (by simp)
    · simp [ha, hb]
    · intro x
      simp [GateOp.eval, lookupTable, Nat.testBit_and]

end Pivot109931

namespace Pivot109931

open PEqualNP.MetaComplexity

def allowance (hi : Bool) : ℕ := if hi then 9 else 10

def credit (hi : Bool) : ℕ := if hi then 2 else 1

def remaining (hi : Bool) (fuel : ℕ) (pending : Bool) : ℕ :=
  fuel - (if pending then credit hi else 0)

def spent (hi : Bool) (fuel : ℕ) (pending : Bool) : ℕ :=
  11 - fuel - (if pending then 0 else credit hi)

theorem BareRun.pending_cost {y : Word} {t : ℕ} {pending : Bool} {bank : List Word}
    (hr : BareRun mask y t pending bank) : pending = true → 2 ≤ t := by
  induction hr with
  | done => simp
  | perm _ _ ih => exact ih
  | one _ _ _ ih =>
    intro hp
    have := ih hp
    omega
  | two _ _ _ _ ih =>
    intro hp
    have := ih hp
    omega
  | pivot => omega

theorem Supply.free {cost : ℕ} {bank : List ℕ}
    (hs : Supply cost bank) (w : ℕ) (h : w = 0 ∨ w = mask ∨ w ∈ bank) :
    Supply cost (w :: bank) := by
  rcases h with h | h | h
  · exact hs.constant w (Or.inl h)
  · exact hs.constant w (Or.inr h)
  · apply Supply.weaken hs le_rfl
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h
    · exact hz

theorem project_mem (hi : Bool) {w : Word} {ws : List Word} (h : w ∈ ws) :
    project hi w ∈ ws.map (project hi) := List.mem_map.2 ⟨w, h, rfl⟩

private theorem subOne (s : Bool) (a v : Word) (r : List Word) :
    ∀ w ∈ v :: kept s a r, w ∈ v :: a :: r := by
  cases s <;> simp [kept]
  tauto

private theorem subTwo (a b : Bool) (x y v : Word) (r : List Word) :
    ∀ w ∈ v :: kept a x (kept b y r), w ∈ v :: x :: y :: r := by
  cases a <;> cases b <;> simp [kept] <;> tauto

theorem Supply.retire {c : ℕ} (hi : Bool) {xs ys : List Word}
    (hp : ∀ w ∈ ys, w ∈ xs) (hs : Supply c (xs.map (project hi))) :
    Supply c (ys.map (project hi)) := by
  apply Supply.weaken hs le_rfl
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  exact project_mem hi (hp w hw)

theorem Supply.appendUnary {c : ℕ} {a : Word} {r : List Word} (hi neg : Bool)
    (hs : Supply c ((a :: r).map (project hi))) :
    Supply (c + 1) ((unaryOrCopy mask neg a :: a :: r).map (project hi)) := by
  have ha : project hi a ∈ (a :: r).map (project hi) := project_mem hi List.mem_cons_self
  cases neg
  · have he : (project hi a :: (a :: r).map (project hi)) =
        (unaryOrCopy mask false a :: a :: r).map (project hi) := rfl
    rw [← he]
    exact (hs.free _ (Or.inr (Or.inr ha))).weaken (by omega) (fun _ h => h)
  · have hh := hs.not (project hi a) ha
    cases hi <;> exact hh

theorem Supply.appendBinary {c : ℕ} {a b : Word} {r : List Word} (hi conj : Bool)
    (hs : Supply c ((a :: b :: r).map (project hi))) :
    Supply (c + 1) ((binary conj a b :: a :: b :: r).map (project hi)) := by
  have ha : project hi a ∈ (a :: b :: r).map (project hi) := project_mem hi List.mem_cons_self
  have hb : project hi b ∈ (a :: b :: r).map (project hi) :=
    project_mem hi (List.mem_cons_of_mem _ List.mem_cons_self)
  have hh := hs.bin (project hi a) (project hi b) ha hb conj
  cases conj <;> cases hi <;> exact hh

theorem Supply.appendPivot {c : ℕ} {a b : Word} {r : List Word} (hi : Bool)
    (hs : Supply c ((a :: b :: r).map (project hi))) :
    Supply (c + (if hi then 0 else 1)) ((mix a b :: a :: b :: r).map (project hi)) := by
  have ha : project hi a ∈ (a :: b :: r).map (project hi) := project_mem hi List.mem_cons_self
  have hb : project hi b ∈ (a :: b :: r).map (project hi) :=
    project_mem hi (List.mem_cons_of_mem _ List.mem_cons_self)
  cases hi
  · exact hs.bin (project false a) (project false b) ha hb true
  · exact hs.free _ (Or.inr (Or.inr hb))

theorem BareRun.finish {y : Word} {t : ℕ} {pending : Bool} {stock : List Word}
    (hr : BareRun mask y t pending stock) (hi : Bool)
    (nc : ∃ x z : Fin 6 → Bool, lookupTable (project hi y) x ≠ lookupTable (project hi y) z) :
    ∀ c, Supply c (stock.map (project hi)) →
      HasCircuitSize 6 (lookupTable (project hi y)) (c + remaining hi t pending) := by
  induction hr with
  | done =>
    intro c hs
    simpa [remaining] using hs.program (by simp) nc
  | perm perm _ ih =>
    intro c hs
    apply ih c
    exact Supply.retire hi (fun _ h => perm.mem_iff.1 h) hs
  | @one t p a r neg save run ih =>
    intro c hs
    have hnext := (hs.appendUnary hi neg).retire hi (subOne save a (unaryOrCopy mask neg a) r)
    have bound := ih (c + 1) hnext
    have e : c + 1 + remaining hi t p = c + remaining hi (t + 1) p := by
      have hmin := run.pending_cost
      cases hi <;> cases p <;> simp_all [remaining, credit] <;> omega
    rwa [← e]
  | @two t p a b r conj ka kb run ih =>
    intro c hs
    have hnext := (hs.appendBinary hi conj).retire hi (subTwo ka kb a b (binary conj a b) r)
    have bound := ih (c + 1) hnext
    have e : c + 1 + remaining hi t p = c + remaining hi (t + 1) p := by
      have hmin := run.pending_cost
      cases hi <;> cases p <;> simp_all [remaining, credit] <;> omega
    rwa [← e]
  | @pivot t a b r ka kb run ih =>
    intro c hs
    have hnext := (hs.appendPivot hi).retire hi (subTwo ka kb a b (mix a b) r)
    have bound := ih _ hnext
    have e : c + (if hi then 0 else 1) + remaining hi t false =
        c + remaining hi (t + 2) true := by
      cases hi <;> simp [remaining, credit] <;> omega
    rwa [← e]

end Pivot109931

namespace Pivot109931

open PEqualNP.MetaComplexity

def GoalLower : Prop :=
  ∀ (hi : Bool) (s : ℕ), HasCircuitSize 6 (lookupTable (project hi goal)) s → allowance hi ≤ s

theorem goal_varies (hi : Bool) :
    ∃ x y : Fin 6 → Bool, lookupTable (project hi goal) x ≠ lookupTable (project hi goal) y := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  cases hi <;> decide +kernel

def IsFree (hi : Bool) (result : Word) (bank : List Word) : Prop :=
  project hi result = 0 ∨ project hi result = mask ∨
    project hi result ∈ bank.map (project hi)

private theorem free_impossible (min : GoalLower) (hi : Bool)
    {t c : ℕ} {pending : Bool} {stock next : List Word} {result : Word}
    (tail : BareRun mask goal t pending next) (hp : ∀ w ∈ next, w ∈ result :: stock)
    (sup : Supply c (stock.map (project hi))) (lt : c + remaining hi t pending < allowance hi) :
    ¬ IsFree hi result stock := by
  intro h
  have nextSupply : Supply c (next.map (project hi)) :=
    Supply.retire hi hp (sup.free _ h)
  have contradiction := min hi _ (tail.finish hi (goal_varies hi) _ nextSupply)
  omega

private theorem build_novel (t : ℕ) (p special : Bool) (stock : List Word) (result : Word)
    (min : GoalLower)
    (freshLow : ¬ IsFree false result stock) (freshHigh : special = false → ¬ IsFree true result stock)
    (sup : ∀ hi, Supply (spent hi t p) ((result :: stock).map (project hi))) :
    Novel mask goal t p special stock result := by
  refine ⟨fun h => freshLow (Or.inl h), fun h => freshLow (Or.inr (Or.inl h)),
    fun a ha he => freshLow (Or.inr (Or.inr (by
      change result.1 ∈ stock.map (project false)
      rw [he]
      exact project_mem false ha))), ?_, ?_, ?_⟩
  · intro eq
    have h := freshHigh eq
    exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
      fun a ha e => h (Or.inr (Or.inr (by
        change result.2 ∈ stock.map (project true)
        rw [e]
        exact project_mem true ha)))⟩
  · intro eql
    have eq : project false result = project false goal := eql
    have h := min false _ ((sup false).program (eq ▸ project_mem false List.mem_cons_self)
      (goal_varies false))
    cases p <;> exact h
  · intro eqh
    have eq : project true result = project true goal := eqh
    have h := min true _ ((sup true).program (eq ▸ project_mem true List.mem_cons_self)
      (goal_varies true))
    cases p <;> exact h

private theorem same_unary (m : ℕ) (neg p1 p2 : Bool) (i j : ℕ) {w : Word}
    (sameMask : m.testBit i = m.testBit j)
    (sameWord : (project p1 w).testBit i = (project p2 w).testBit j) :
    (project p1 (unaryOrCopy m neg w)).testBit i = (project p2 (unaryOrCopy m neg w)).testBit j := by
  cases neg <;> cases p1 <;> cases p2 <;>
    simp_all [unaryOrCopy, unary, project, Nat.testBit_xor]

private theorem same_binary (conj p1 p2 : Bool) (i j : ℕ) {a b : Word}
    (ha : (project p1 a).testBit i = (project p2 a).testBit j)
    (hb : (project p1 b).testBit i = (project p2 b).testBit j) :
    (project p1 (binary conj a b)).testBit i = (project p2 (binary conj a b)).testBit j := by
  cases conj <;> cases p1 <;> cases p2 <;>
    simp_all [binary, project, Nat.testBit_and, Nat.testBit_or]

theorem BareRun.agrees {m : ℕ} {y : Word} {t : ℕ} {p : Bool} {xs : List Word}
    (hr : BareRun m y t p xs) (p1 p2 : Bool) (i j : ℕ)
    (sameMask : m.testBit i = m.testBit j) (hp : p = true → p1 = p2)
    (all : ∀ w ∈ xs, (project p1 w).testBit i = (project p2 w).testBit j) :
    (project p1 y).testBit i = (project p2 y).testBit j := by
  induction hr with
  | done => exact all _ (by simp)
  | perm eq _ ih => exact ih hp (fun _ h => all _ (eq.mem_iff.1 h))
  | @one t p a r neg save _ ih =>
    apply ih hp
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact same_unary m neg p1 p2 i j sameMask (all a List.mem_cons_self)
    · apply all
      cases save <;> simp_all [kept]
  | @two t p a b r conj ka kb _ ih =>
    apply ih hp
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact same_binary conj p1 p2 i j (all a List.mem_cons_self)
        (all b (List.mem_cons_of_mem _ List.mem_cons_self))
    · apply all
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto
  | @pivot t a b r ka kb _ ih =>
    apply ih (by simp)
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have eq := hp rfl
      subst p2
      have ea := all a List.mem_cons_self
      have eb := all b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases p1 <;> simp_all [mix, project, Nat.testBit_and]
    · apply all
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto

private theorem forcedRows {t : ℕ} {h k : Word} {r : List Word} {kh kk : Bool}
    (tail : BareRun mask goal t false (mix h k :: kept kh h (kept kk k r)))
    (diag : ∀ w ∈ h :: k :: r, w.1 = w.2) : PivotRows goal h k := by
  have hd := diag h List.mem_cons_self
  have kd := diag k (List.mem_cons_of_mem _ List.mem_cons_self)
  have edges (i : ℕ) (hi : (goal.1 ^^^ goal.2).testBit i = true) :
      h.1.testBit i = false ∧ k.1.testBit i = true := by
    have different : (mix h k).1.testBit i ≠ (mix h k).2.testBit i := by
      intro collapse
      have same := tail.agrees false true i i rfl (by simp) (by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact collapse
        · have mem : w ∈ h :: k :: r := by
            cases kh <;> cases kk <;> simp_all [kept] <;> tauto
          exact congrArg (fun a : ℕ => a.testBit i) (diag w mem))
      simp only [Nat.testBit_xor, project, Bool.false_eq_true, ite_false, ite_true] at same hi
      rw [same] at hi
      simp at hi
    have kbit : k.1.testBit i = true := by
      by_contra hzero
      have e : k.1.testBit i = false := by cases hx : k.1.testBit i <;> simp_all
      apply different
      simp [mix, Nat.testBit_and, ← kd, e]
    have hbit : h.1.testBit i = false := by
      by_contra hwrong
      have e : h.1.testBit i = true := by cases hx : h.1.testBit i <;> simp_all
      apply different
      simp [mix, Nat.testBit_and, ← kd, e]
    exact ⟨hbit, kbit⟩
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  · rw [Nat.testBit_and]
    cases he : (goal.1 ^^^ goal.2).testBit i
    · simp [he]
    · simp [he, (edges i he).1]
  · rw [Nat.testBit_and]
    cases he : (goal.1 ^^^ goal.2).testBit i
    · simp [he]
    · simp [he, (edges i he).2]

private theorem diagonal_unary (neg : Bool) (a : Word) (h : a.1 = a.2) :
    (unaryOrCopy mask neg a).1 = (unaryOrCopy mask neg a).2 := by
  cases neg <;> simp [unaryOrCopy, unary, h]

private theorem diagonal_two (conj : Bool) (a b : Word) (ha : a.1 = a.2) (hb : b.1 = b.2) :
    (binary conj a b).1 = (binary conj a b).2 := by
  cases conj <;> simp [binary, ha, hb]

private theorem regular_spent (t : ℕ) (p b : Bool) (hf : t + 1 ≤ 11)
    (hc : p = false → t + 1 ≤ 9) : spent b t p = spent b (t + 1) p + 1 := by
  cases p <;> cases b <;> simp_all [spent, credit] <;> omega

private theorem regular_room (t : ℕ) (p b : Bool) (hf : t + 1 ≤ 11)
    (hc : p = false → t + 1 ≤ 9) (hm : p = true → 2 ≤ t) :
    spent b (t + 1) p + remaining b t p < allowance b := by
  cases p <;> cases b <;> simp_all [spent, remaining, credit, allowance] <;> omega

theorem normalize_run (lower : GoalLower) {t : ℕ} {p : Bool} {xs : List Word}
    (h : BareRun mask goal t p xs) :
    t ≤ 11 → (p = false → t ≤ 9) →
    (p = true → ∀ w ∈ xs, w.1 = w.2) →
    (∀ hi, Supply (spent hi t p) (xs.map (project hi))) →
    MacroRun mask goal t p xs := by
  induction h with
  | done => intro _ _ _ _; exact MacroRun.done
  | perm hp _ ih =>
    intro cap fuel diag sup
    refine MacroRun.perm hp (ih cap fuel (fun p z hz => diag p z (hp.mem_iff.1 hz)) ?_)
    intro hi
    exact Supply.retire hi (fun _ h => hp.mem_iff.1 h) (sup hi)
  | @one t p a r neg save tail ih =>
    intro hf hc hd hs
    let v := unaryOrCopy mask neg a
    have sub := subOne save a v r
    have nofree (hi : Bool) : ¬ IsFree hi v (a :: r) :=
      free_impossible lower hi tail sub (hs hi) (regular_room t p hi hf hc tail.pending_cost)
    have hneg : neg = true := by
      cases neg
      · exfalso
        exact nofree false (Or.inr (Or.inr (project_mem false List.mem_cons_self)))
      · rfl
    subst neg
    have available (hi : Bool) : Supply (spent hi t p) ((v :: a :: r).map (project hi)) := by
      rw [regular_spent t p hi hf hc]
      exact (hs hi).appendUnary hi true
    apply MacroRun.one save (build_novel t p false _ _ lower (nofree false)
      (fun _ => nofree true) available)
    apply ih (by omega) (fun h => by have := hc h; omega) ?_ (fun hi => Supply.retire hi sub (available hi))
    intro active w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact diagonal_unary true _ (hd active _ List.mem_cons_self)
    · apply hd active w
      cases save <;> simp_all [kept]
  | @two t p a b r conj ka kb tail ih =>
    intro hf hc hd hs
    let v := binary conj a b
    have sub := subTwo ka kb a b v r
    have nofree (hi : Bool) : ¬ IsFree hi v (a :: b :: r) :=
      free_impossible lower hi tail sub (hs hi) (regular_room t p hi hf hc tail.pending_cost)
    have available (hi : Bool) :
        Supply (spent hi t p) ((v :: a :: b :: r).map (project hi)) := by
      rw [regular_spent t p hi hf hc]
      exact (hs hi).appendBinary hi conj
    apply MacroRun.two conj ka kb (build_novel t p false _ _ lower (nofree false)
      (fun _ => nofree true) available)
    apply ih (by omega) (fun h => by have := hc h; omega) ?_ (fun hi => Supply.retire hi sub (available hi))
    intro active w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact diagonal_two conj _ _ (hd active _ List.mem_cons_self)
        (hd active _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · apply hd active w
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto
  | @pivot t h k r kh kk tail ih =>
    intro hf _ hd hs
    let v := mix h k
    have sub := subTwo kh kk h k v r
    have room : spent false (t + 2) true + remaining false t false < allowance false := by
      simp [spent, remaining, allowance]
      omega
    have nofree := free_impossible lower false tail sub (hs false) room
    have available (hi : Bool) :
        Supply (spent hi t false) ((v :: h :: k :: r).map (project hi)) := by
      have price : spent hi t false = spent hi (t + 2) true + (if hi then 0 else 1) := by
        cases hi <;> simp [spent, credit] <;> omega
      rw [price]
      exact (hs hi).appendPivot hi
    apply MacroRun.pivot kh kk (forcedRows tail (hd rfl))
      (build_novel t false true _ _ lower nofree (by simp) available)
    exact ih (by omega) (by omega) (by simp) (fun hi => Supply.retire hi sub (available hi))

end Pivot109931

namespace Pivot109931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity BatchElim

def inputOf : Fin 6 → ℕ :=
  ![0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def diagonalInput (i : Fin 6) : Word := (inputOf i, inputOf i)

theorem input_list : inputWords = List.ofFn diagonalInput := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem input_lookup : ∀ (i : Fin 6) (x : Fin 6 → Bool), lookupTable (inputOf i) x = x i := by
  decide +kernel

theorem supplyInputs (hi : Bool) (bank : List Word) (sub : bank.Sublist inputWords) :
    Supply 0 (bank.map (project hi)) := by
  refine ⟨[], by simp, by simp, ?_⟩
  intro w hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
  have hin := sub.subset hz
  rw [input_list] at hin
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hin
  have hproj : project hi (diagonalInput i) = inputOf i := by cases hi <;> rfl
  refine ⟨Sum.inr i.val, by simpa [statValid] using i.isLt, ?_⟩
  intro x
  change (List.ofFn x).getD i.val false = _
  rw [hproj, input_lookup]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def pivotWitness : Fin 6 → ℕ := ![26, 20, 18, 19, 6, 6]

def pivotTwin (i : Fin 6) : ℕ := pivotWitness i ^^^ 2 ^ i.val

theorem input_relevant : ∀ i : Fin 6,
    goal.1.testBit (pivotWitness i) ≠ goal.1.testBit (pivotTwin i) ∧
    mask.testBit (pivotWitness i) = mask.testBit (pivotTwin i) ∧
    (∀ j : Fin 6, j ≠ i → (inputOf j).testBit (pivotWitness i) = (inputOf j).testBit (pivotTwin i)) := by
  decide +kernel

private theorem allInputs {t : ℕ} {bank : List Word}
    (sub : bank.Sublist inputWords) (hr : BareRun mask goal t true bank) :
    bank.Perm inputWords := by
  have nd : inputWords.Nodup := by decide +kernel
  refine (List.perm_ext_iff_of_nodup (sub.nodup nd) nd).2 ?_
  intro w
  refine ⟨fun hw => sub.subset hw, ?_⟩
  intro hin
  rw [input_list] at hin
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hin
  by_contra absent
  have contrad := hr.agrees false false (pivotWitness i) (pivotTwin i)
    (input_relevant i).2.1 (by simp) (by
      intro z hz
      have hs := sub.subset hz
      rw [input_list] at hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
      have hne : j ≠ i := fun he => absent (he ▸ hz)
      exact (input_relevant i).2.2 j hne)
  exact (input_relevant i).1 contrad

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofCircuitSize
    (lower : GoalLower) (h : HasCircuitSize 7 Shape109931.target 11) :
    MacroRun mask goal 11 true inputWords := by
  obtain ⟨gs, out, clean, size, valid, computes, chain⟩ :=
    Shape109931.clean_chain (lower false) (lower true) h
  have sameLo : (fun x : Fin 6 → Bool => val gs 7 out (Fin.snoc x false)) = Shape109931.low := by
    funext x
    rw [computes]
    exact (show ∀ z : Fin 6 → Bool, Shape109931.pivotLast (Fin.snoc z false) = Shape109931.low z
      from by decide +kernel) x
  have sameHi : (fun x : Fin 6 → Bool => val gs 7 out (Fin.snoc x true)) = Shape109931.high := by
    funext x
    rw [computes]
    exact (show ∀ z : Fin 6 → Bool, Shape109931.pivotLast (Fin.snoc z true) = Shape109931.high z
      from by decide +kernel) x
  have pair : wirePair gs out = goal := by
    simp only [wirePair, sameLo, sameHi]
    decide +kernel
  have differs : (wirePair gs out).1 ≠ (wirePair gs out).2 := by rw [pair]; decide +kernel
  obtain ⟨fuel, bank, budget, subset, run⟩ := clean_to_bare gs out clean valid chain differs
  rw [pair] at run
  have hi := lower true _ (run.finish true (goal_varies true) 0 (supplyInputs true bank subset))
  have fuelIs : fuel = 11 := by simp [allowance, remaining, credit] at hi; omega
  subst fuel
  have diag : ∀ w ∈ bank, w.1 = w.2 := by
    intro w hw
    have hm := subset.subset hw
    rw [input_list] at hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
    rfl
  have normal := normalize_run lower run le_rfl (by simp) (fun _ => diag)
    (fun hi => by simpa [spent] using supplyInputs hi bank subset)
  exact MacroRun.perm (allInputs subset run) normal

theorem twelve_of_no_run (lower : GoalLower)
    (closed : ¬ MacroRun mask goal 11 true inputWords) :
    ∀ t, HasCircuitSize 7 Shape109931.target t → 12 ≤ t := by
  intro t h
  by_contra tooSmall
  obtain ⟨C, legal, size, correct⟩ := h
  exact closed (ofCircuitSize lower ⟨C, legal, by omega, correct⟩)

end Pivot109931

namespace Pivot109931Dual

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity BatchElim

def dualGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < L)) then ⟨GateOp.or, g.inputs⟩ else ⟨GateOp.and, []⟩
  | GateOp.or =>
      ⟨GateOp.and, g.inputs.filter (fun i => decide (i < L))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < L then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | op => ⟨op, g.inputs⟩

def dualGates (L : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGate L g :: dualGates (L + 1) gs

theorem dualGates_length (L : ℕ) (gs : List Gate) : (dualGates L gs).length = gs.length := by
  induction gs generalizing L with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dualGate_ok (L : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate L g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGate L g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr (Or.inl rfl), hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => exact ⟨Or.inr (Or.inl rfl), by simp⟩
    | cons i rest =>
      dsimp only
      split
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩

theorem dualGates_ok (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok L g (hgs g (by simp))
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

theorem getD_map_not (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (w.map (!·)).getD i false = !(w.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
  simp

theorem dualGate_and_all (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = true) :
    (l.map fun i => (w.map (!·)).getD i false).any id = !(l.map fun i => w.getD i false).all id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [getD_map_not w i hall.1, ih hall.2]
    cases w.getD i false <;> cases (l.map fun k => w.getD k false).all id <;> rfl

theorem dualGate_and_oob (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = false) :
    (l.map fun i => w.getD i false).all id = false := by
  induction l with
  | nil => simp at hall
  | cons i l ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    by_cases hlt : i < w.length
    · simp only [List.all_cons, decide_eq_true hlt, Bool.true_and] at hall
      rw [ih hall, Bool.and_false]
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      rw [hwi, Bool.false_and]

theorem dualGate_or_aux (w : List Bool) (l : List ℕ) :
    ((l.filter (fun i => decide (i < w.length))).map fun i => (w.map (!·)).getD i false).all id =
      !(l.map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hlt : i < w.length
    · simp only [List.filter_cons, decide_eq_true hlt, ite_true, List.map_cons, List.all_cons, List.any_cons, id_eq]
      rw [getD_map_not w i hlt, ih]
      cases w.getD i false <;> cases (l.map fun k => w.getD k false).any id <;> rfl
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      simp only [List.filter_cons, decide_eq_false hlt, ite_false, List.map_cons, List.any_cons, id_eq]
      rw [hwi, Bool.false_or]
      exact ih

theorem dualGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · rename_i hall
      exact dualGate_and_all w g.inputs hall
    · rename_i hall
      have hfalse : g.inputs.all (fun i => decide (i < w.length)) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [GateOp.eval, List.map_nil, List.all_nil, dualGate_and_oob w g.inputs hfalse, Bool.not_false]
  · unfold dualGate; rw [h]; dsimp only
    exact dualGate_or_aux w g.inputs
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i rest =>
      dsimp only
      split
      · rename_i hlt
        simp only [GateOp.eval, List.map_cons, List.headD_cons, getD_map_not w i hlt, Bool.not_not]
      · rename_i hlt
        have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        rw [hwi]; rfl

theorem dualGates_wires (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    ∀ w : List Bool,
      wiresFrom (dualGates w.length gs) (w.map (!·)) = (wiresFrom gs w).map (!·) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hx => hgs g' (by simp [hx])
    change wiresFrom (dualGates (w.length + 1) gs)
      (w.map (!·) ++ [(dualGate w.length g).op.eval
        ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)]) =
      (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).map (!·)
    rw [dualGate_eval w g hg]
    have hstep : w.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => w.getD i false))] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by simp
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    rw [← hlen]
    exact ih hrest _

theorem wiresFrom_length (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]; simp; omega

theorem dual_size {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have he := hev x0
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    rw [hdef] at he
    exact Bool.noConfusion (he.trans hx0)
  refine ⟨⟨dualGates n C.gates, C.output⟩, dualGates_ok n C.gates hfan, ?_, ?_⟩
  · simpa [Circuit.size, dualGates_length] using hsz
  · intro x
    let y : Fin n → Bool := fun i => !x i
    have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [y]
    have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
        (C.wires (List.ofFn y)).map (!·) := by
      change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
      rw [hxy]
      have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
      rw [hdg]
      exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
    have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn y)).length = _
      rw [wiresFrom_length]; simp
    change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
    rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
    exact congrArg (!·) (hev y)

end Pivot109931Dual

namespace Donor0

namespace PEqualNP.Outside.V_meta_77310__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xee888888ee888888ee888888ee888888ee888888ee888888ee888888ee888888
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xee88c888ee88c888ee88c888ee88c888ee88c888ee88c888ee88c888ee88c888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8a8e8a8c888c888e8a8e8a8c888c888e8a8e8a8c888c888e8a8e8a8c888c888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8a8a888888888e8e8a8a888888888e8e8a8a888888888e8e8a8a888888888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccc0c000cc00c000ccc0c000cc00c000ccc0c000cc00c000ccc0c000cc00c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeee8e8a8ee88c888eee8e8a8ee88c888eee8e8a8ee88c888eee8e8a8ee88c888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 25), (10, 11), (10, 26), (17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 2, 9, 9, 10, 10, 17, 17, 18, 18, 24, 24]
def r2sG : List Nat := [3, 3, 11, 25, 11, 26, 19, 25, 19, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11034175346947]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa43d7899
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00f000000c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (28 * (i % 8))) &&& 0xfffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c3cc003320cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe8ebcea8b775df
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (12 * (i % 8))) &&& 0xfff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (12 * (i % 8))) &&& 0xfff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (21, 29), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 6, 6, 9, 9, 10, 10, 10, 12, 13, 13, 17, 17, 18, 18, 21, 21, 22, 22, 24, 24, 28, 28]
def r2sG : List Nat := [3, 3, 7, 7, 14, 11, 25, 11, 14, 26, 14, 15, 29, 19, 25, 19, 26, 23, 29, 23, 30, 25, 26, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [24279921528323, 30842329629465, 24245444346638, 11115595107866, 30876889907993, 11034242649603]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fbe6a1d
  | 5, 0 => 0xea902df2b41bdfa3aade5e7092b4184b2f84b7ed26fc623b14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00ff00f0f0f0f055555555ffff0000ff00f000ccccccccaaaaaaaa
  | 0, 1 => 0xff00ff0000fffffffff0f033333333fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3510c56510b5a36105365095368105675105365145
  | 6, 0, 0 => 0x365105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (32 * (i % 8))) &&& 0xffffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000007807f833c3839f9879afff0007807000330734067865
  | 0, 1 => 0x1fe01f000fffffff073ccf8cb9e7c7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaa9207d57fc33c3a39510710fff9207d57d42b75f7eaef8ef
  | 0, 1 => 0xaa00f0006dfffffd7148a081befdff
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (25 * (i % 8))) &&& 0x1ffffff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (25 * (i % 8))) &&& 0x1ffffff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7d7316f6
  | 5, 0 => 0xc730a12259ebe1ec599be9b21f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc8100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 45), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 10, 10, 12, 13, 13, 33, 33, 34, 36, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [3, 3, 7, 37, 7, 14, 11, 11, 14, 14, 15, 45, 35, 37, 35, 37, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46236063567363, 45243891057445, 46236013232910]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (48 * (i % 8))) &&& 0xffffffffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fc0fc0c38e3c3341b20c3c4d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff808fe0fe0ebaf3cb757f75dfcdf
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (24 * (i % 8))) &&& 0xffffff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (24 * (i % 8))) &&& 0xffffff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (22, 54), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 17, 18, 21, 21, 22, 22, 33, 33, 34, 36, 38, 38, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [3, 3, 7, 37, 7, 19, 19, 23, 53, 23, 54, 35, 37, 35, 37, 39, 54, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [24280326087939, 41872008807205]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe1109710
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000f000f000f000f0ff000000ff0000f000f000000000cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (56 * (i % 8))) &&& 0xffffffffffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0061c79cfc0fc1870000cd3290619ad
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe8475d79cfe0fc1d75422dd77baefbff
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (23 * (i % 8))) &&& 0x7fffff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (23 * (i % 8))) &&& 0x7fffff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 14), (10, 14), (10, 26), (12, 14), (18, 26), (22, 30), (22, 54), (24, 26), (28, 30), (38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62)]
def r1sG : List Nat := [6, 10, 10, 12, 18, 22, 22, 24, 28, 38, 38, 42, 42, 44, 50, 50, 52, 56, 60]
def r2sG : List Nat := [14, 14, 26, 14, 26, 30, 54, 26, 30, 46, 54, 46, 58, 46, 54, 58, 54, 58, 62]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [46343539530254, 46274618723866]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (63 * (i % 8))) &&& 0x7fffffffffffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f83e18e63a93b48de77
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe40fabe9aeefeb7b5fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (19 * (i % 8))) &&& 0x7ffff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (19 * (i % 8))) &&& 0x7ffff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 10, 12, 13, 13, 13, 17, 17, 18, 18, 21, 21, 21, 22, 22, 22, 24, 24, 28, 28, 33, 33, 34, 36, 38, 38, 38, 41, 41, 41, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [3, 3, 7, 37, 7, 14, 11, 25, 11, 14, 26, 14, 15, 29, 45, 19, 25, 19, 26, 23, 29, 53, 23, 30, 54, 25, 26, 29, 30, 35, 37, 35, 37, 39, 46, 54, 43, 45, 57, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [24280326087939, 46274820053518, 46356523260163, 41837649068837, 24447174381110, 14551990281497, 46236013232910, 24245444346638, 45338380337957, 42039359636278, 24246098729219, 46343522687246, 46236331216395, 11034780640515, 11090431386894]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 34
  | 6 => 352
  | 7 => 380
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2a01f55
  | 5, 0 => 0xf71c1030f35478adf0f3d00ecda9a18ccd2f0d72cba49ca0c62054c7b604b11ab434601dab23472da73d02eca2ff17439bc7570798d4f316954ea561898d221b850740506a0153b269eba6dd6910729162dcee3259df37c5543736a35387c43c377c4b013420ed10240dc12d2187b16c202215df1e96755d0df5b9800d213aee0ca3b5de01e740e7
  | 6, 0 => 0x2d7eac952d6ecb4f2d02a99b2c5e54df2b8ad274298caa252967649127bf8f032791efa1254f9c3424c14856241a1c8a228ee92222725c4621f40ce021d6d258212acd6b21203ea3203f2ac82020e0731ea9381d1de8e6291d815c911c32209c1ba8fd461b7a5ef31af080381ae554351ae508631a81704b19f58fc018917f94185ae16017fb6373176c3e871765f31f170095b5149a449b13e889c512e6d7151182c6e910fafe6d10ee9665108dfb000e615dc80da2053a0d9b8d3b0c76b2fc0a3edfed0a077844097f425508eb11d108c071760816162107fe25ca07183318070b6e2705eca6a30573298d0567fa510558271f03fe10b502d338cd027b432e
  | 6, 1 => 0x6412729763b6134d632c349263274522628562b16280cd0860c081b75fae7b465f3c4a0f5f16df6a5f0cf0095e656a0e5e3446a55d915def5d6eca4c5d03b9ec5c7a379c5bfa05395b33ec8a592a4abf58dbfe4c58c2049757258dfa563267f65597600d557784d6549d984f542533df53b9ba095051ca7b4f8a3cb44f5a6fd74e7421054e2ee3624d8edfa44ce69ba94b0cf1054a81d6d9499b524549473550484290cf475821f245d63c98448e9c8343cfd022433fa33f4197cdb1417ae7e7404969473cc117773c9b41913c5d338d3a34dc6539a6d15b39368b373899aedb38650d4237bf889d358231293456a4b433f5467332998b1f329818b032008a29
  | 6, 2 => 0x92f9ae4292b50c7c91d7069f9180cfe59129b3918f6a7ab58f1475508ce6acb38c0b847c8b34a47b8ae435ad8a7a9db889f2d53c88fcfe5587347efa862496c98577d885855e7e3f84ffe6e484fccbd1849fcae68498e7e7847b5ba082e41c91827c97cb8277192480f5fc99801009e77f7587317e6b005c7d384bf87cc86c177bdfce387a70f60179e743ee79bb57ff798360047976ef167901513c7891b1e478734632776db15b72ca43b171fe05ed718e49e470802da06ebef2bf6df384186da41e236d40830a6cf1b3e06c55d0e46b2ac9b66a145e3369627b62689eda76685c94cd6718656866fae65966e4cb6d667b89e2661ba8b465b4e9b46539ae46
  | 6, 3 => 0xc0dbe775c0aefa8cc0a8d512bfc27170bf625b31bd15ea60bcf80b4bbb9554cdb9a1b450b853a286b75e26bbb749d50ab6c22164b5ed3c51b533f09fb369e4f5b13c9edfb0b75f6cb068d3c5afedb434af5aa227aeb1faadae7a07f8ade90eb5ada61f2eac637b96ab7045a5ab6b67d5ab42051eaaf860f8a9d0c5fca9a8a6c1a8fc3611a8255610a76b4f4da7454648a6768364a4e81d8ba4bc745ba406231da2dee76ea2b12677a296fa28a0fdb8f19f67cab99efdaaf79d00bb7c9c6f54319b5bb1f19b52b2589b3a3cb69a006161999c3abc997f147c99428cac99179fc897ef9c39967933609582637995225003942d0a499419aea4936a0d26934f2dc4
  | 6, 4 => 0xea5f97caea0d4859e9c4d5cfe7b6c98ee54da7b3e542f83be53c6fd6e2923d9de23c15bbe1c1513be1546b9ce0b0c46fe0a810e3df9bd708df4068ffde3eef08dd71a4dadd580b4fdcadea1cdc530cc6dc240b61dbc78eb0da45b2f1d96a2915d83420ded7df67fbd77483cad66e3168d666a11bd59f3171d51552b6d3ca8f6fd2b65212d29d8d76d24b31b6d222218ed1a51e2fd1256833cf6ae6fbce8f36dcce604b23cde714bccd4223a3cd029b64caf6f347cad7f953ca011952c949a14ac8bf4a13c85246a6c84bbe41c803b5f7c7e9128dc75cace6c73d1a81c5e610b9c576664ec4f09b0fc406c3f6c3a85e1ec23ae89fc1fd94bec1438dfbc13d0596
  | 6, 5 => 0xff99db15ff2ee50eff0d80a2fe6faf54fdf4a2a0fdaefc54fd90beb6fc02cecffafd6680fac0f34cf9669f98f95590f2f760f6a9f6b5bc52f6af865bf62b4b74f6045146f5c49b4af4fbad49f35752b0f2ab5983f07ed4a2efa703a7ef83d443ef12d323eec8be8bed23d1e5ec5ed828ec41d777ec2e8c2beb9e1ad9eb1a9bc8
  | 7, 0 => 0x2ad2a9b428a5bcb426f479f926c74c0626b609292572009524f1d90e242a74e022d42c94225227cd21f40ce020bd10b42039fdd71eb180c41d0c61251c7f660e1c1160c61c02e4e51ae5543519b15e6819728323196939d218bc18ae186222731780280516ed244d169ad4dc168319a4159b56a614445611141f8fdd140ddc3213b478a211f546a611c9fc59107ac064106602d20ecd7e060eccb7400e62c7b30de1f81f0db6ae630d7a66490d359d660a5133e10a4a180909d69a710801277907852a5a07540f0806e4120e06d33f740626d891058c8cb8046cf47e0451cc9a02fbbdeb02c7e1c601dd076b01c0cf2f0185e19d00f26ece007bfa2a002f4827
  | 7, 1 => 0x52b2351450c1bb7d509f8ca34f1c75a54eb1e7524d2885244cd3f7294cae6cf64c8d80f44b36c4a049c137dd48bfad1f48be36e948a30f4847c09368477294e6470ecdb246e757da46cd9c50452bb7f64514c0b444aae8624488eff643cfd02242a809fe408d44063fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3cc117773ca49d893bcc4b8e3ba453603aefec363a9cdd1a3a2919be3913ae5c386dc67538495668376a4f693661bf2535db239335958136356e0b5e34bd92e333ac4949333c7658325683a631c32ec3315f0dca30b17a1b30a941482ff00c9c2ee5f83b2e7627092cfda1512cf45da32ceb381e2c9d909e2b5379482ad82ba3
  | 7, 2 => 0x80cb92078077f7197dd7bdf57db3707d7db0481d7c3a52057b901b097b7c8fb07b3302f57a98c0657a92380079fc07f678e4f5a277e48d2577cbd182773a3b4c770282c076abcfae764d3db5739f2b397278be2071e3fb2171a8d4f070f150466f36b6b86f014b916ee55b736d7b8cdc6bfb0bf96bbf6b7e6afb3f026ad54276690b0d396874221a686021f6679e3ab86722ad0067103ec565962e4f655e0be164bb1a68644d15206438425e63ff7f4763d8096f62fdd92b62a89ff760c081b7608a602b606aaea56013f4555faaa4325db7a25f5d3edab75b8b47325b1760205a910ab55a0f56b158bcfd2355a96084555e780a53e4bf65537f76e652bef5e2
  | 7, 3 => 0xa8aceb64a888922ba7de7870a77db8c7a64e8b36a5ef21d7a5cfa42ba4234630a3ac4ce7a304b735a1f4e361a039bc459f57d0349ee8d9bc9deb9d439ce2885c9c26fc249b4c7f429b0132a19a31aaa699fd434d9839f57d97e41072967edfc8956af0e495546bd094ea215094acc952939ae55b9353153f93494f8992a935379244de839242763790dec3a28f8b65ae8f0950aa8ef463db8ed4acb68cac4f718c0b847c8b9a7c8c8b3625d88ac1d328895dd9a188c8f86088ad1ada878389bf868acfaf861a5c8185db428985b3ccb1859d96c6857f377784fccbd184689b4d84135e9583b31a7d83490ab0824f20f6824ebd768130b34b8128f3f380d5b09b
  | 7, 4 => 0xd0bc3a17d03a22d3cff609b7cedaf033ce16f6e3cdef810bcdef7705cd52d7cdcbd6d1cbcbcb9f73cb78c448cad7f953c9d81675c9ad816cc9ac6cdec98e47ffc90dcec6c82a4e78c7abb727c66c1ee5c629c73fc58557c3c5825014c3753fb4c2d474bfc2157f87c11b76cfc060a091c02871dec026c9e4bf75efa6bf42ed9bbebd2cbbbe769f18be620e8cbd15572dbab4727aba47a138ba427f45ba2b822db7f96484b7794bf6b749d50ab65b2236b5e0fc76b5c668b8b4659c05b40c0b47b275c1e6b0b62913b0b06ff8b03b1c5fafd73875af359018ae08364cadf62d26adf473f8adcd7c31ad7136f2ab7128a0aabb0592a99d0106a9536d8da8fc3611
  | 7, 5 => 0xff123350ff0a3806fdf4a2a0fd1304b1fce97b37fc68aba3fc4e4806fbadfa39fab21684fa4e329afa359d84f99e9bb1f92dd199f8ec2452f8037aa5f687dafdf61649e1f46969daf3caa704f38a0ecff1dccc71ef2e9b0fedacebaced98e6d4ed6973f8ece046c1ec7b5624ec663512ec4ae460ebed4b1aeb406b8feace13c6eab44034ea5d0618e9a376e3e9877a69e9430aa7e8a202a5e72b167be604fcffe50d18f3e4e004dee4386609e2760958e1f09bdde173acfee0637ff5dea4ce9eddb2f137dd44ebefdcf66048db2c04c2dae1e332d6363344d5f72ec6d43a869fd2c7c583d24ac501d175aa0ed111535a
  | 8, 0 => 0xf9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa5d0888ea42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ff00cc00ff00cc00f0f0f0f0f0f0f0f0cccc8888cccc8888fff0f0f0ff000000f0f0f000f0f0f000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f00000c0c00000ffff0000fffffff0fff000000000ff00f000ff00f000cccc3333cccc3333ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3
  | 0, 2 => 0xeeee0000eeee0000e0e0e0e0e0e0e0e0f0f0f0f0500050005555555555555555eeeeeeee00000000ee00ee00ee00ee008888888888888888ff0000ffff0000ff
  | 0, 3 => 0xffff0000ff000000f0f0f0f0c0c0c0c0f0f0f0f000000000a5a5a5a5a5a5a5a5f0f0f0f0c000c000ff00ff00ff000000f0f0f0f0f000f000cc33cc33cc33cc33
  | 0, 4 => 0xf0f0f0a0f0f0f0a0ff00c000ff00c000ff000000ff000000cccccc88cccccc88ffffff00ffffff0000ff0fff00ff0fffaaaa5555aaaa55553333333333333333
  | 0, 5 => 0xff00fa00ff00fa00ffcc0000ffcc0000cc88cc88cc88cc88aa55aa55aa55aa559999999999999999f00ff00ff00ff00fccccc8c8ccccc8c8f0f00f0ff0f00f0f
  | 0, 6 => 0xaa00aa00aa00aa00fff0f0f0fff0f0f000000000ffffffff0000ffcc0000ffccfafafafafafafafaa0a0a0a0a0a0a0a000ff00ff00ff00ffeeeeeeeeeeeeeeee
  | 0, 7 => 0xcccc0000cccc0000ffff0033ffff003300000f0f00000f0fffff000fffff000ffcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ffff8888ffff8888ffaaffaaffaaffaa
  | 0, 8 => 0x555500005555f3f3f3f3f3f3f3f3ffccffccffccffcccc00cc00cc00cc00ffffaaaa00000000ffffffffcc00cc00fffff0f000000000fcfcfcfc00000000
  | 0, 9 => 0xfffff0f0fffff0f00c0c0c0c0c0c0c0c00000000fafafafaffffffff0f0f0f0ffafafafa00000000f8f8f8f8f8f8f8f80f0f0f0f0f0f0f0faaaa0000aaaa0000
  | 0, 10 => 0xffffffffffff0000ccc8ccc8ccc8ccc8ffffccccffffccccff00ff0fff00ff0ffff0f0f0000000005050505050505050ffffffff0000ccccffffffff11111111
  | 0, 11 => 0xffffffff888888880000eeee0000eeeeffffffffcc88cc88f0f0f0f0f0fff0ff0055005500550055ffffaaaaffffaaaaffffffffcccccccccccccccccc00cc00
  | 0, 12 => 0xf3f3f3f3000000000303030303030303ffffffff03030303ffffffffff000000fff00000fff0000000000000f0f0f0f0f0f0f0f0f3f3f3f30000000033ff33ff
  | 0, 13 => 0xf000f000f000f000eaeaeaeaeaeaeaeaffffffffff00ff00ffffffff0a0a0a0affffffff0c0c0c0cffff1111ffff1111f0f00000f0f00000000000ff000000ff
  | 0, 14 => 0xffff00aaffff00aafa00fa00fa00fa00ffffffff0f0f0000ff11ff11ff11ff11ff00ff33ff00ff33fcf0fcf0cc00cc00ff00ffaaff00ffaafff0fff0fff0fff0
  | 0, 15 => 0xf000f000f000fcccccc00cccccc000f0f0f0f0c0c0c0cffff3333ffff3333333300003333000000000000fcfcfcfcffffffff000f000f0000fff00000fff0
  | 1, 0 => 0xffffffff000055550000000077777777ccccc0c0ccccc0c000000000fffff0f0ffffffff00000f0f0707070707070707c8c8c8c8c8c8c8c8ffff0000ffff00ff
  | 1, 1 => 0x3300330033003300ff88ff88ff88ff88000f0f0f000f0f0f00ee00ee00ee00ee0f000f000f000f0000000000ffffaaaaffff3333000000000077007700770077
  | 1, 2 => 0x777700007777ffffffff050505050000f0f00000f0f0ffffffff0f000f00ffffffff550055000000ffff0000ff00fafaf0f0fafaf0f0ff33ff33ff33ff33
  | 1, 3 => 0xffffffbbbbbbbbbbbbbbbb2222222222222222f8f8f8f80000000000ff00cc00ff00cc00ff00f000ff00f0fcfcf0f0fcfcf0f0f8f8f8f888888888
  | 1, 4 => 0xfaf0faf0faf0faf03030303030303030ffffffaaffffffaa0f0f0f0f0f000f000033003300330033cccccccccc88cc88fffff000fffff000faaafaaafaaafaaa
  | 1, 5 => 0xfff0fff0ffffc0c0ffffc0c0f1f1f1f1f1f1f1f1fffffafafffffafaffffffffaaaaaaaacccccccc8888888800003333000033330505050505050505
  | 1, 6 => 0xfefefefefefefefe00cc00cc00cc00ccfffffffffafafafa0000000055555555ffffffff333333330e0e0e0e0e0e0e0e00000000eeeeeeee1111111111111111
  | 1, 7 => 0xccc0ccc0ccc0ccc0eeaaeeaaeeaaeeaa0000cccc0000ccccfffffffff0f0f0f0ffccff00ffccff000000000000ff00ffffffffffcccc00004444444444444444
  | 1, 8 => 0xffeeffeeffeeffeefcfcccccfcfcccccfafaaaaafafaaaaacccccccccccc0000ffffa0a0ffffa0a0ffffffffaaaa0000ffffffffffffff00ffffaa00ffffaa00
  | 1, 9 => 0xffffffffffffaaaa00f000f000f000f0eecceecceecceeccffffffffeeeeeeeefff0ff00fff0ff00fffafffafffafffa5555000055550000ffaaaaaaffaaaaaa
  | 1, 10 => 0xfcf0fcf0fcf0fcf0ececececececececffffcc00ffffcc005500550055005500ffffffffffffcccc0000aaaa0000aaaa0000ff000000ff00ffa0ffa0ffa0ffa0
  | 1, 11 => 0xfffffffffcfcfcfceeeeaaaaeeeeaaaaffffffffffaaffaa000000000000fffffffcfffcfffcfffcffffffffaa00aa00fcccfcccfcccfcccfffffffffff0fff0
  | 1, 12 => 0xffccccccffccccccfffffcfcfffffcfc0f0f00000f0f00000000000033333333ffffeeeeffffeeeefffffffffffff0f00a0a0a0a0a0a0a0afffffff0fffffff0
  | 1, 13 => 0xaa00aa00aa00aaffffffccffffffccffaaff00ffaaff00eeeecccceeeeccccffc0ffc0ffc0ffc000ff000000ff0000ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0xa0c1d002051f091e010050c1d01000e5070a09011c50a091b011450a1a1901005070a0518005070917161150a0915011450a05131211507100501005090f01000e50a0d0c010050709050b005070a090800507060504005
  | 5, 0, 1 => 0xa0c1d01145072e052d0050a091b00205070a05012c5091b01000e5251d0201005070a09052b5070a2a010050a091d2900507092801005072527010050a261d0100507250524005230305010050a1d010022507090501215
  | 5, 0, 2 => 0x70a12161150a2f1d01005
  | 6, 0, 0 => 0x73c0905010060905131701006090501140e3562e09050100356070a090524006070a1e0100316070a0919011460a051d011431607093b3a000e63909051d01006072325050114607380501370e60a360901003560709050100346070a3301323160709053017116
  | 6, 0, 1 => 0x7090501484760a09461d010060a45051d440060739090500206430a05010031642090501000e6070517120100641090501000e607050114310e60a09400501146072e0501003160a09051420356070605013f006073e0905010060a091d01003d6070a380537206
  | 6, 0, 2 => 0x500a0905010060a06051d01006072e0501440064f0a1d01003160a091d01004e60a090501004d6070a0c0501146000a0c1d01005420a0905002064c0a0501003160a4b05010031607090100490e60a094a1d01006071f090100496410a090500206070a051420316
  | 6, 0, 3 => 0xa09011449356590a090558006570a091901006070a094a0020607060501000e6070a090556006070a3801374960755093f00496070a54050100607094a01000e60a365309010060a0d0501003160a091d011452651090501000e6070a09002049607450544000e6
  | 6, 0, 4 => 0x4c090100490e607050100310e6420a091b01006071f05010031609051d00200e6070a091600206075a060501006420a090100496075506053f0060a09331d01146070a0114493160739090100496070a45052d006070a06050020607091601000e60709051701146
  | 6, 0, 5 => 0xa0905010060639090501003565f090501000e6070a3b3a003160a09051d30116591f0905010060755053f0031607090501005e65d0a0905010064c0a090020496070a454400496070a095c01006070a0500203160a380501373565509053f00356070a0501375b6
  | 6, 0, 6 => 0xa051d120100607550905040060a09050020626072e0905011460d63090501006410a050100316091d0100490e60739050100316070a36090114607090530110e65f0a090500206090501000e626070a096101006070a091e01146070a0601004960a05011431356
  | 6, 0, 7 => 0xa090513002064c0a0905011460a094b05011460a094a010035607250501006860a09670500206070a0100493160a45054400356430a090501146070a093a00666091d013a000e65a430905014860a091d0020496650a090501006640a09050114609051301000e6
  | 6, 0, 8 => 0xa091d6e010066d0a091e010062325051d010060a0d090501146070a4a01003166c0a0901004960a0605010035607090020490e64f0a091d011466309051d010066b0a09050100607051201000e6076a0905010060a091d3a002060a09461d00206074f096900206
  | 6, 0, 9 => 0x70a7305010060a0972050100607091901000e65a09051d01486071f091901006070a093011496051d0100310e60763090500206070a16010031607710501000e64f0a0c1d010060770636f010065f0a0901004960a030905010060a091d6f01146070a051200206
  | 6, 0, 10 => 0x70a706f011464f0a0d09010060a0c051d0100607090501140e60709050100786071f090501146077705010031609400501000e60a09761d01006090500200e356070a0919002060a051d0020316000a091b010050723250500206750a090100496070a740501006
  | 6, 0, 11 => 0x70a6f01007f6072505017e006075509053f14607096901003d6070a093016116070c0501000e6070a0901007d6077c0905007b6070a090514206075a090548206070a12010049607050020310e60a094005002060a090501007a6790a0905010064c0a010049316
  | 6, 0, 12 => 0x723250100496070a053011316072e3805010060a050100316260a091d018500609051d17010060a09050100846830a090501006070a090100826070a0c05002060763090100496070a093b3a146070a093b8100607800905010065f0a0501003160a09053011356
  | 6, 0, 13 => 0x70a090114496075a09014849607010049310e6070a0501008860a090020493560a1d013a003160a05120100356074f6901003160a05130100316420a090501146070a121601006410a090501146090100490e356870a0905010060a1d0100493160a09050100866
  | 6, 0, 14 => 0x7090501009260a09331d002060a09911d01006070a4505441466309050100356070a9005008f6070a0020493160a8e051d01006070a0901008d6070a0501008c60a091d01008b6410a0c05010060a090501008a60709051700206890a09050020609331d01000e6
  | 6, 0, 15 => 0x91d01000e956070a0916011462e09051d01006070a190100316070a8e05002060a36091d0100607093301320e60a09053013116070a060501146078e0501000e60763050100316070a090500206940a090100496930a0905011462325050100356070a0c0100496
  | 6, 1, 0 => 0xa400501003160a050020313560a09051d14206070a0501009b60709170100496070a0501009a60a09991d010060a09980501006070a0530121160709050100976070a093332206960a09050100607091e01000e65a09050148356050100310e35609051d01140e6
  | 6, 1, 1 => 0x7090514200e60a090501009f64309250501006072e0905002066b0a09010049643090501000e6070a09059e9d6070a3609002064c0a090114496590a0919010060a0c0501003560a051312010060a094a9c01006070a050114316075a050148316070a091e00206
  | 6, 1, 2 => 0x70a090100a46070a054400a364c0a090500206070a8e01004960a094b0500206510a0905010064f091d01000e6070a0905a2006430a090500206a10a091d010060a090c1d010060a09a01d01006640a0905002064c090501000e6094b0501000e6070a090529006
  | 6, 1, 3 => 0xa091d0100a860a09a71d0100607051701003160a091d6f002060a0d0905002060a010049313560a091d011449607250502010060a0905011462609051701003564f0a091d00206070a094600a66091d6f01000e6070917160100607a52505010060d090501000e6
  | 6, 1, 4 => 0x7452e0544006ae0a091d01006070a051201146640a090100496070a09ad01006ac0a091d0100607090114490e60a331d0100316072e090100496ab0a091e010060a091d013a146590a0905aa006074f0969011460a091d01810060709053f00a960a09051301146
  | 6, 1, 5 => 0x763090501146070a090100b260a09050100b16070a706f0020607090500200e6070a090132a86071f090500206070a090511b060a38051d013760a09050100af60a094033010065509051d3f00607706f01000e6070a091420496074f0c69010060a8e050100356
  | 7, 0, 0 => 0xa09050100373570709050144000e7005f0a090501006074f090501000e7070a0905017e00707452e09050100707a10a090501007070a70050100317070a09a005010075707090501000e7070a09050100b476d070a090500207070a453805010070709053001000e70a09051d0100487b3070a090500207
  | 7, 0, 1 => 0x7550a090501147070a09050048207070a09050114497000a091d0100496070a3809050114707230a09010049700070a090530116070a09054400207074f0a090500207070a05010031b67000a090501006260709056f01000e7ab070a090501147b5070a09050100757070a090500207070a09053000207
  | 7, 0, 2 => 0x70a33050100317070a090100493170007090100490e6070a0905013a147070a0905012d007070a09050100ba7070a09050181007000a091d013a00600074f096901006070a09050100a87070a09a70501007b9070a090501007070a09050100b87070a09056f00207070a09b705010070a0933050100357
  | 7, 0, 3 => 0x74f0a090100497230a090501003570a4509051d0100757070a09010049742070a090501007070abb090501007070a09300100497075a0a0905010074f410a09050100707ae0a09050100700070a090020496070a0501003231700070a0512010066d070a09010049707ac0a090501007070a05690100317
  | 7, 0, 4 => 0xbc070a09050020700070a091901006000a051d010031659070a0905011470745090501000e700072325050100607230a05010031707390a090501007070a09010048497070a38250501007070a0905be01007070a09050100bd7070a8e090501007bc07090501000e7070a09014400497000763090501006
  | 7, 0, 5 => 0x7050100310e6070a09301601007000a09050020356070a38090501007c2070a090501007c1070a090501007070a090501003d7077063090501007070a4509050020707c00a090501007070a09050114207070a090501bf0070a09050100313570a09051d013f0070a093b051d0100700090501000e356
  | 7, 0, 6 => 0x70a09053f00207070a093b0500207070a053001003170a09050144003575a430a0905010074f0a09050100357070a0946050100700070a050020316070a090100498b76d070a05010031707093b0501000e707550a0905010070a090530010035700070a090501146070a0905015800700075a090501486
  | 7, 0, 7 => 0x7a50a090501007070a05010048317070ac7090501007070a090501145276d590a090501007070a09c60501007070a09c50501007074f0a050100317070a70090501147070a090501004e7070a090501c400700070a0c05010060a090501004835757070a05010031707c30a090501007070a094a0501007
  | 7, 0, 8 => 0xcc070a0905010075a0a09051d010070709050100140e75f070a090501007070a90090501007000709051701006070acb090501007070aca090501007070a09050114c97070a090501007f7000a090100493560a09051d0100147070a450901004970a0925051d01007070ac80905010070a09051d01000e7
  | 7, 0, 9 => 0x70a05010031ce707550905013f007070a0905cd01007070a09050020a67070a090500142070a0905301301007074f0a700901007070a09250500207070a09056901147070a09330501147070a090500200e7070a09013f00497070a093b0100497000a09331d01006070a0905010020700070a010049316
  | 7, 0, 10 => 0x70ad0090501007070a090500209d700070a09330132607090501000ebd7bc070a050100317075a0a09050020700070a8e0501006070a053012010070a450905010035759070a091e01007070a090500208f7070a09050100a97075a09250501007070a093b013a007cf070a090501007075a090501000e7
  | 7, 0, 11 => 0xa09051d0100117d3070a0905010070a0905013f003576d070a0919010070a093b050100357ab07090501000e700070a091e0100607090501000ed27550a09051d01007000a05010031356000a09051d0114607090501000ed1707230a0905011470a3809051d01007070a70090501007070a45050100317
  | 7, 0, 12 => 0x70a45050144007070a09050114317070a05013f00317070a3b0501003170755090501000e7070a09050114d470007090501140e600072e090501006070a090100144970709050100490e7ab070a0905002070738090501000e7070a09250100497070a09050100b67070a090100490e700070a360901006
  | 7, 0, 13 => 0x70a09050011207070a0946050020757070a090501147070a09330501007070a09053001147004c0a090501006075a0a09010049707550a09050020700070a090514206070905013a000e70709050100110e7070a09050020497070a380905002076d070a09050114700640a09050100607d50a090501007
  | 7, 0, 14 => 0xa0925050100357070a09056f011470a090501000e357070a09056e01007000a091d6f01006070a09050104007070a09050100667070a0905019e007070a09050144147d8070a090501007074f0a090501147070a09d70501007004f0a091d01006070a0905d60100707555a090501007070a09053a00207
  | 7, 0, 15 => 0x5a0a09050100357070adb090501007070a090500207b7070a09050100b07070a38090100497070a050100143170a700d09050100707230a0905010075907090501000e7070a050100310e7da070a090501007ab070a090100497074f0a0c05010070a09051d01002070a0905010014357070a09d90501007
  | 7, 1, 0 => 0xb3070a09050100700070a706f01006075a0a0501003170007090501000e600071f090501006070a09010011497dd070a090501007070905301701007077c0a090501007576d0a090501007070a09050100dc7070a9009050020759070a09050020707550a0901004970709050100200e700070a090114496
  | 7, 1, 1 => 0x70a3805013760770090501000e7070a090501005b700075509053f006bc070a090501147070a0905300100707550a060501007070a0905300111707e00a090501007df070a09050100700070a090500206070a093b3301007070a090100494e7070a0905de010070a09334b05010070a7009051d01007
  | 7, 1, 2 => 0xa0905010011357070a3805010031759070a09010049707e30a090501007070a09050185007070a70090500207e2070a090501007550a09050100357000a09050114356ab070a050100317070a09010049e1700070a093b3a006074f0a0905010070a3809050100357070a450905011470a09051d0100377
  | 7, 1, 3 => 0x70a0905003720759ab0a09050100707e60a090501007070a09010049e57070a0905013f147070a093b050114700420a090501006070a090100204970a093b4005010070a0933051d0100707550a05010031700070a050114316070a09050100e470709050100370e7000739090501006070a05010049317
  | 7, 1, 4 => 0x70a0905003220764070a090501007230a09051d0100700070a094a01006070a09056900207070a09330500207070a0991050100700070a4505440060709050100320e70709330501000e7070a0905010068700070a090100496e8070a090501007070ae7090501007070a05013a00317070a05010011317
  | 7, 1, 5 => 0x7ed0a09050100700070a091601006070a090501140e70723090501000e7070a45090501007070a09050114b87070a3609050100759070a050100317070aec090501007070a0905eb010070a0905010020357070aea090501007070a05010031e9700070a060501006070a09059e00207070a70090100497
  | 7, 1, 6 => 0x70a093b0501007075a0a0905011470709050100310e70a09051d300100700070a050100316070a05010031ee7070a09990501007000a09051d0020607230a090500207070a05010020317070a090100374970a09051d010031707090501000e957070a09050100a370009051d01000e6070a09250501147
  | 7, 1, 7 => 0x70a09050020317070a090501004770007090500200e6070a090501aa0070a09051d01440074f0a09051d010070a7009050100357077c0a0905002076d07090501000e76d071f090501007070a09330100497004c0a090100496
  | 8, 0, 0 => 0x70a09050100377070a7009050100700070a090501006070a0905010020759070a090501007070a0905013a007070a0905010011707550a09050100700070a090501146070a09050100497070a38090501007ab070a090501007075a0a090501007070a09050100147070a09250501007070a090501000e7
  | 8, 0, 1 => 0x70a090100496070a09056f01007070a09050100487070a09050144007074f0a09050100757070a090501007070a0905300100700070a0905002066d070a090501007070a090501003170007090501000e6000a09051d0100607230a090501007070a09050100327070a09056901007070a09330501007
  | 8, 0, 2 => 0x70a0905013f007070a093b050100700070a050100316000a09050100356070a45090501007bc070a090501007
  | 9, 0, 0 => 0x70a090501006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := ((dictB (i / 128) (i / 8 % 16)) >>> (64 * (i % 8))) &&& 0xffffffffffffffff
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe0000000f003801e000700cc0c0f19f8783c03800001c60000fc0c0f1e000000cc0c0019f8780003838e81c607320070706039f0cd
  | 0, 1 => 0xcc0c0f00000030000fffe0007ffffc0fff00000000f00c001e007800038c7161c678cdfff0001fff8000f00ff01e007fc030707e67c180f1
  | 0, 2 => 0x3f00001ff800000000e01f8703ccc0c0f18000800ff8f8f9fc60f3203f3fee00000000003f0000077c000000000000000f0000ffe00003f
  | 0, 3 => 0xfff0001e000000cc0c0f01c00030cc0c0f00000000338380863e770ecc0c0f00000000f00ff01e000000cc0c0f180078000c73816039870d
  | 0, 4 => 0xcc0c0019f8780cf000001e000000f000001e00000003838001c60700fffff01fffffc00ff3ffe1ff87ff007f8f80398f32fc7c717e39f8cd
  | 0, 5 => 0xf00c701e0078c0f380001fc60000000380000007000f807f81c670f2fc0c011e000800c3fc00f807f80303800e01c60030cc03f0f9f807c3
  | 0, 6 => 0x70000070c0fc0c0f1ff8783c0000001fffffff000ffe80007ff2cc7c7f79f9f8fd0000000038700c0ff00fe1ff803f03f3fee1fff7ff
  | 0, 7 => 0x3800001c60000fff0017fff800d0003f0e00007c3fff000ffff8003cf8f8f99fe7f3e00000e01c00030fff0001fff8000f07ff07e39ffcd
  | 0, 8 => 0xf8f80000f32fc7c7f7ff9f8fdf38ffe9fc67ff200038000000700fff07060000000ffffffe0000700fffc0f00000000cf8f8f80000000
  | 0, 9 => 0xfffc0f1ffff83c0383808006070200000019f9f8fdffffffe60787c3cc7c7f60000000cc0c0f19f8783c33f3f0e60787c300700000398000
  | 0, 10 => 0xffffffffff800000038e01c00730fff38e9fff8732f00ff0fe007fc3fc0c0f00000000cc0c0f19c00830ffffffe0000732fffffffe000800
  | 0, 11 => 0xffffffe00000000003fee00077ffffffffe0000700cc0c0f19fff83f0f800f81c60032fff0707ffff0cdffffffe1c6073203838e80000700
  | 0, 12 => 0xfc7c7f60000000307070660180c1ffffffe60180c1fffffffe000000fc00001ff8000000000019f8783ccc0c0f1ff9f8fd0000001ffff8ff
  | 0, 13 => 0xc00c001800780000707e61f9f0fdfffffffe007fc0ffffffe00180c1ffffffe0060702fffc011fff8800cc000019f8000000000fe000003f
  | 0, 14 => 0xfff0007fff800dc00c70180078c0ffffffe6078000fc0ff11e007fc0f00ff17e007fcdcc0f8f00000700f00ff07e007fcdfc0fff1ff87ffc
  | 0, 15 => 0x3f000e007800303838001c6070033f3f0e0060702fffc717ffff8cdfc70001e39800000000019fe7f3effffffe0078003000fff00007ffc
  | 1, 0 => 0xffffffe0000f320000001fffffff03800e01c600300000001ffff83cffffffe00007c333f3f0e60787c300000e01c00030fff0001fff803f
  | 1, 1 => 0xf00c701e0078c0f00ff01e007fc003f3f0e00787c303f00ee1ff803f3003f0060007c00000001ffff0cdfffc71600000000ff00fe1ff803f
  | 1, 2 => 0xfffe0007fffffffffe6060702000c0f0000783cffffffe60007c0fffffffe000f00000fffe0007fc0cc7c0f19f9f83cfc7ff17e39ffcd
  | 1, 3 => 0x1fffffffc7c717e39f8cd0070706039f0cdcc0c0f000000000ff00e81ff80320ff00f01ff803ccf8c0f19fe783ccc0c0f00000000
  | 1, 4 => 0xcc0c7f19f878fccc0c011838780cfffff07fffffcd33f3f0e60007c00c70016039800d03838e80000700fffc001ffff800c07c707839f8cd
  | 1, 5 => 0x1ff87ffcfff00e1fff8030fc0c0f1ff8783cfffc7f7ffff8fdffffffe039f0cd03838e80000000000c71600078cd33838086060702
  | 1, 6 => 0xcffffff9ffffff03800e81c60032fffffff9f9f8fd0000001fc60f32fffffffe39f8cd03f3f0e00787c300000001fff7fffc0c011e000800
  | 1, 7 => 0x38e01c007300073f06039f7cd00038e80000732fffffff9f8783cf38ff01fc67fc000000001ff803fffffffe1c6000003838e81c60732
  | 1, 8 => 0xf3fffeffffffffcf838e99fe0732cc707079f9f0cd03838e81c60000fff0001ffff00cffffffe0398000ffffffffffffc0fff0701ffff0c0
  | 1, 9 => 0xfffffffffff0cd0c000f01f8003c0383fe81c677f2ffffffe1fff7fffc0ff01ff87fc0fc7fff7ff9fffdff80001fc60000f070707e39f0cd
  | 1, 10 => 0xcc0f8f19f87f3c03838e81fe773efff3801fff8700f00f801e000f00ffffffffff8732000070600070cd000ff000007fc0f00ff01e387fcc
  | 1, 11 => 0xfffffff9fe7f3e03f07061fff0cdfffffffe39ffcd00000000007fffff8fff9ffe7ffeffffffe00070c0c38f8e99c67f32fffffffff87ffc
  | 1, 12 => 0xf3838e9fc60732ffff8f9fffff3e33f000060780000000001e39f8cdfff3fefffff7fffffffffffff83c007070600180c1ffffff1ffffffc
  | 1, 13 => 0x70006039800dfffffe9ffffff2f07ff01e39ffc003f38e81ff8732f00ffe1fc07ff00ff00001ff8000ffffffffc67ff2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe1204008f24bd41e953fe0cd2d2f59f87a3cab929ab5ce9557ff6f6f5fb56488cd2d2c19f87a20ab9b9eb5ce9f7754f4f3ea7bf1df
  | 0, 1 => 0xcd2d2f41205a3c000db7e0005b7fff6fff41204008f24f641e957ea0ab962955cec408fff2481fffa480f24ff41e957fe099494e13c91ab4
  | 0, 2 => 0xfff2481fffa480cd2d2f59f87a3ccd2d2f51a04a28ab0b0c15840e20ffffffe1204008f24ff41e957fe0009092a04a9157f24243fe95249f
  | 0, 3 => 0xfff2481fb52480cd2d2f51e85a3ccd2d2f412040086626234c7c741ccd2d2f51a05a28f24ff41e956480cd2d2f59b07a28a62b9554a41f68
  | 0, 4 => 0xcd2d2f59f87a3cf24b441e953ea0f242401e952480ab9b9eb5ce9f77fffffc1fffffe00db09be16a815f54f9440a7baaa05464614a316088
  | 0, 5 => 0xf24ff41e957fe0fbd2481fdfa480a29b96b4ce9f775944f80b1171c0009092a04a9157c09d24b892fa23ab9b9eb5ce9f77cd2098b9f82143
  | 0, 6 => 0x5044f00a1171c0ff6f6f5ffd7ebc0000001edfbff7000db6a0005b77ddfdfffbfbfbff4424234878701c0db00be16a801fffffffffffffff
  | 0, 7 => 0xab920815ce8400fff2495fffa488000090a0000143fff248bfffa483efbfbffdfeff7f89090e11c81a34fff2dabfffb5d7f6fff7feffffff
  | 0, 8 => 0x90400000a20dd6d6f5bf97abcfbdffebfdffff7a20b9414841f60fff6fbe1204008fffffff5a45f68ffff6f41204008efbfbfe1204008
  | 0, 9 => 0xffff6f5ffffebc229290a40685430000001adbbbf7ffffffe727c5cbddfdffe1204008cdbdbff9fafb7f32d2d0a60785c354f0400a7ba080
  | 0, 10 => 0xffffffffffe488ab9b9eb5ce9f77fffbdebfffbff7f24ff4be957fe3ff6f6f4120400889090c11800a20ffffffe1205b7fffffffe1204008
  | 0, 11 => 0xffffffe16ad15f000db7e0005b7ffffffff5eedf7fcd2d2f59fafa3f09000801000000fff6fbfffff5dffffffff5eedf7fab9b9eb5841f60
  | 0, 12 => 0xdd6d6f4120400810404002010080ffffffe3214088ffffffffb56488ff62481ffd248000000018d83a34cd2d2f5bf97abc0000000a5ba097
  | 0, 13 => 0xc00d2418907a20ddfdfffbfbfbffffffffffb57fe8ffffffe323c1cbffffffe526c54bfff2481fffa480cd200819f82000000003e000001f
  | 0, 14 => 0xfff24bffffa49fd04df41a917be0ffffffe727c488f24ff41e957fe0f24ff55e957fe8ef2fbf55a45f68f24ff7fe957fffff6fff5ffd7ffc
  | 0, 15 => 0x9000a0028003ab9b9c15ce9f6032d2d0a4068543fff6695fffe4885460400a3120800000001cdebf77ffffffe122c00b000db740005b7c
  | 1, 0 => 0xffffffe1204a280000001e952ea0ab9b0e15ce9e340000001edfbeb4ffffffe120414b3242400605048089999eb1ca9b77fff2481fffa497
  | 1, 1 => 0x5044600a116080f2dff6bedffff7009090a00281430db00be16a801f3242d0060505c00000001edfb5d7fff669412040080d200941200008
  | 1, 2 => 0xd2540004a28ffffffe5244408000d2740005a3cffffffe72545c8fffffff5a44e28000db7e0005b68ddfd6f5bfbfabcf66ff55eb57fe8
  | 1, 3 => 0x4a9b7754f4f3ea7bf1df5464614a316088cdbdbfe12040080db00aa16a80170db00b416a801cefbf2f5dfefe3ccdbdbfe16ad15f
  | 1, 4 => 0xdd6dff5bf97bfc44242148306008ffffffffffffff32d2d0a60505c004200140200008ab9b9eb5ce9f77ffff6c1ffffea0d4fdf7fafbfbff
  | 1, 5 => 0x1edd3ff4fffb4e1fffbeb4cd2d2f59f87a3cffffffffffffffffffffeb7bf1dfab9b9ea14a91570004214000400822020004040400
  | 1, 6 => 0xffffffffffffff09900aa14a8017fffffffbfbfbff00000014840e20ffffffeb31608832d2d0a60785c30000001edfbff700000000000000
  | 1, 7 => 0xab0b9e15cc1f74f6fff7feffffff000996a0001b77fffffff9f87a3cfbdffc1fdfffe0000000004a8017fffffff5eec408ab0b0c15840e20
  | 1, 8 => 0xffffffffffffffefbb9ebdfebf77ddf4fbfbfbf1dfab9b9eb5ce8400fff66b5ffff49cffffffeb7be088ffffffffffffe8fff6f81ffff5c0
  | 1, 9 => 0xfffffffffff5df0d200b4168001cfbdffebfdffff7ffffffffffffffff6ffc1ffd7fe0ffffffffffffffab020815840400f6f6f3fefff5df
  | 1, 10 => 0xef2fbf5dfc7f7cefbfbffdfeff7ffffbdc1fffbfe0a20b0414840e20ffffffffffffff0004b3e000515f000db400005b60f66ff75efd7ffc
  | 1, 11 => 0xfffffffdfeff7ffff6fbfffff5dfffffffffffffff00000000001b77ffffffffffffffffffffeb3171c8eb9fbebddeff77fffffffffd7ffc
  | 1, 12 => 0xfbdbdebfdfbff7ffffffffffffff32d240060784800000000a112080fffffffffffffffffffffffffebc10d0d0a20381c3ffffff5ffffffc
  | 1, 13 => 0x4b003e06a801ffffffebffffff7f6fff41effffe0fffbdebfffbff7fb4ffe1fdd7ff40db008016a8000ffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := ((dictP1B (i / 128) (i / 8 % 16)) >>> (56 * (i % 8))) &&& 0xffffffffffffff
def p2At (i : Nat) : Nat := ((dictP2B (i / 128) (i / 8 % 16)) >>> (56 * (i % 8))) &&& 0xffffffffffffff
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 239 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 239 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 239 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 239 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 16
  | 6 => 293
  | 7 => 325
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc579d0bd7eba7c7ca77ae4cc644afa7c2f2f18fa96a8531a3d32317a002bcf991c655dd83dd7e927f758731646d9be61ebd5b371c32209c0bfb824902c31dfc
  | 6, 0 => 0x35389f9734e1be4134bd92e33459aef9340c055d325683a630b17a1b2cfd4cb22c05dd8b2baf016a2ad82ba32a4abc0b29767d2f282d84df26833e652608ac44253f8be524c5114123ed20eb23a8da94228dce742039fdd71fe205301e8569621d7550671cb356241bdc203c1aed5d0e1a3d0b5f19b9c86818a288701783d36c1780280516e53d67167b58e81658ec56153315f214c746c7146dd6781411bdaa13ffc75f13b13c8e1305faff1274662d124c5a830f39231c0eccb7400d8687440d7be6840d7a66490d5babb30ce919930a5a9dcf08e5298e088b9c37071ebcc606e4120e06b6b95905eb79380524aa2c023e59480012918d0010041b000f0637
  | 6, 1 => 0x72d87a3471c71b6c71a8d4f0706fc19e6ff442ca6f7cb01d6ee8d5556ed9c95b6c5e9d6669f194fb69904ec9684ea6b86821124f66c490a2658913c664ef0a7e62fdd92b62d8cb5d60050ef15d3edab75c173fbb5a85e4375a75721d5a1ac1b158d7e68458bcfd2355e2737254f6b5bf54aaacd353c061ca514d96cf50fcb6f2506d52fe4fce462c4ecd1a174dcd39b04b3060ba4ae1d1054a94ba1748bfad1f47f6dbed47a969a647989971466a846245eb319d45701e2244e317154421a80f43bdc42543a5743a421d8d75417c5d4240fb2d0a3fa021c53f8b2cfe3f313b653e51fe3b3d7b1e3a3c394efb3bcc4b8e3bb15ba6395f96ae37ee6b1136e64155
  | 6, 2 => 0xad81abe0ac207a85ac0d8531aa939139aa4ba25ea99d6bb8a8cc5a0fa6e386d1a5d0888ea4c46b8ca24d3e86a22d274ca204a732a190249aa1745b989ed629319e6e1c509e2dbe589dccd3d09c887de89c029e899b27740c993cbbb598f4c39198b5e8a7983f16299794217296261ff695bdb7e2939ae55b9309a0c390fb286990defff58ef463db8e6a85208e26e5f78d52ba738ccf16f68a7a9a9d88d6051288b703e688ad1ada84689b4d83e137158341e6cc819b4b088103242c80f382ad80d5b09b7d1d729b7baa5c767acc2fde7a98c0657a9238007a3119df7a2be2bb7a2269da78b9448078249e1f772d50a8764d3db57603a2dd74f8b2c073fbe2cc
  | 6, 3 => 0xdcc9e4eedba5c180db2c04c2d83c1955d78489b0d6d828a2d45296d2d43a869fd290422dd23889ebd2303464d000bef7cf57e870cf2c69f5cf171212cef40486cdef7705ccd7abf8cc90497ccc3c097fcb9f62becb7a0fdfc9ac6cdec89d7b8fc80f6476c7807e31c7230208c6fa342cc6d23c35c5627f99c463bb14c4374b3ac3248b03c2d474bfc2c2898fc060a091bf169989bebd2cbbbd47c05ebd15572dbb2d697cb9720104b9719e2ab95247afb7d054ceb7beecdcb6187b80b574c2ceb56049b5b53b688ab3667e10b2a00218b28d777ab2003480b194ccd3b0b62913b0414e66b03b1c5fb0167aacafd73875afcd8ea5aecae8e0ae9a2948ae651889
  | 6, 4 => 0xfd03f230fca0da56fba0428cfad792e2fad3ffe0facfb439fa9321d7f99e9bb1f9963cc4f914bcf6f61649e1f615496af5ece40cf524d273f38a0ecff36d449cef8bcdfbef0690bfee2d6990ee12c54ded9afd1cecf662d8ec7b5624ec6f887bec17723aebed4b1aeb34bbdaea72c138e8434d79e8197b1de59a4bdce4e004dee4db98e8e3e26edddeb9fbbcdea4ce9eddbc8b86
  | 7, 0 => 0x375c328c36c151b1358f846f3578c84e34d1c21a33513a6031b30d7c313507a630c2219f3092a0e22ee9e7722d6782ad2aa95048292e66d928f2496d250869ae25029ba324c4815c241a19e72358f6eb22f2b3902232fccd21da3c20212bd5321ed943511dbf2e791c91f0b51b9b06e31a93f4c61a28899f19e4b4771983ef5b196926bf19570811194d07b418b98c20189246be17c2485d17a485a0169ead13167ebc1d1658ec56161ad83314c25be7147be17a147387c813ec0a33131d3b54122bc8a90f88aeee0f52f7e70db3a33c0d31a8270b8bbf6b0ae68dfb09c8d28f06c8af8105a02dba0544cdf60499b2c10402104d0346c6ec02f5fddb02cb0995
  | 7, 1 => 0x61b0ce8d61279f2a603fd0126001d5a75fecffb25eec2d245e4f53365e4e7aea5d017f515bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb57c4634856713ef9563d6c9d560409b255fdc57d55e7a0d654bb1162538ed0be5310cae8526f455b52652dd55164663951529dc4509cfade50429db54f85907a4e31041e4d2f3c8a4cfebf194cccf8674ca3de694c50a0f34c1021324b550f714b0d465447e56217479da6ee479295b946f3f1d646d9577145d1eda14541e84844efaef6448b584244333198417604ab4125de8a40fd5c89409f8ab4400015073fe16c1f3f1911403d628f123d084ce73c5cd0913c394efb3b9517d93b8c25f93889bf72
  | 7, 2 => 0x9c0a3ca09bea8a5f9bca85189b2c66e99b0e758499d4553f9941b91698fd6fd79794217297941ecf96f519d9966e67f094ffe11f94dbd1b49492ddb29437159c91ffdd0791869cbe911bcb6190943691902d5b0c8ff96af68e6a85208d8425078b1d15ca8a7a9a9d8726336285cf5b4385a3bc0f84d2c17584013fe78302b3d6812fe8bb80b18522804dee4d7f2d59fd7dc3c7c37ac3e1087a5ac63379ff8fe9794886ac78ba6f2e77d5519e75a3370771cfbe347128b497711403f86f1f7e7a6cb455396c96dad26bf88c416a75398c69904ec96986998d6941528868f8c50e67e36ec2679b211f67108e52664a2e4d6608c4136430b85d626c61f962125aeb
  | 7, 3 => 0xd0774f61cdc8ba32cc3c097fcc39a4bbca94fea2c972257ac8357a45c724aea6c708d5a6c68acfd0c5ca4838c4cca2acc43bc065c3827a75c18ac36bc169a7a0c0a94172c09467eac08ae272c088584abc1d1430bbc46b4fbb5f66ffba11faf3b99fd817b9653685b95ca379b8db3bf4b8b93da7b7aa7e56b6e02c80b40748eeb401a675b37b151bb19e29acb1838f47b158ad0fb14a7c74b0bd8805b0316723afe37ca7af99e6ccaf0a244eacd99b96ac584a90aba7945faa7319c3aa6baa8ba85bc329a837e8f9a6ea9da8a6bea662a5dd0329a5d0888ea4a77657a42a80b8a3dc3944a3bebdf8a0e18795a0c6aa12a07a6a93a022680c9de491ff9cee05e0
  | 7, 4 => 0xfd76da79fcd4c3e5fba0a51cfaa3a2ccf9554771f85d4df5f75ba0adf542c7dcf303c3f4f2c3d571f29bf981f071128bf05ab396f04782b3efb5a3deeeca28f2ee9b0dd6ee18b783ee12c54dedbd194fec61777fec58a0dbec23b66cec01c0ebebf3dd49eac36ef1eaac3b0be9e3dfc4e8f3ed30e7baf5ffe78c552be7311744e6527f1ce5f93c5de5f2c308e45de151e3412cc1e1edd638e1df1b87e183f5d5e010dfbadf1b03fdde7c5035dccedae9dc851221dc5b1b28dc06615adb7c6105db27b5cbdabcacbbdab6ff36da5e734eda067d68d982c8fbd916e5cfd80e38fad7fdd228d7ca020fd7c3a15ed71460e3d6a4388cd35f5289d358ca24d271ba71
  | 7, 5 => 0xff33d146fee73185fee14d72febb539efe971ab2
  | 8, 0 => 0xfe971ab2c708d5a6a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc810100000000000010000000000001000000000000100000320d02020000000108100000000000000100000000c810100000000c810100000001081000000000000001000000010810000000531092020000000108100000000010810000000000c8101
  | 6, 0 => 0x4000000000000300000000000010000000000002000000000000000000000000020000000000001000000000000000000000841020000000000000000000000a102000000000000000000000000010000000000001000000000000300000000000000000000000002000000000000200000000000000000000000004000000000000100000000c810100000000000040000000006102000000000000300000000000010000000000002000000000000300000000000010000000048102000000001210200000000c8102
  | 6, 1 => 0x1000000000e102000000001210200000000d01020000000006102000000000e1020000000000000000000001210200000000000000000000000001000000000000400000000000020000000000001000000000000100000001081000000000000001000000000000400000001081000000000000001000000000000100000000000000000000000000000000000000000000000000020000000000000000000000e10200000000000000000000084102000000000000400000000000030000000000004000000000a102
  | 6, 2 => 0x400000000000000000000000001000000000000100000000061020000000000002000000000000100000000000000000000000000000000000000300000000000030000000000003000000000e10200000000000020000000000001000000001210200000000d01020000000000003000000000000400000000000000000000000004000000000000100000000000000000000000004000000000000300000000000030000000000002000000000610200000000d0102000000000e10200000000c81020000000000001
  | 6, 3 => 0xe102000000000000400000000000030000000000001000000000000200000000c8102000000000000300000000000040000000000000000000000000200000000000020000000000004000000000a1020000000000004000000008110200000000021020000000081102000000000e1020000000000000000000000000400000000000020000000000001000000000000000000000481020000000000000000000000a10200000000000020000000000001000000000000100000000000010000000000003000000000a102
  | 6, 4 => 0x10000000000001000000000000200000000021020000000000000000000010810000000000000020000000000004000000000000000000000000000000000000004000000000000300000000000040000000002102000000000000100000000000010000000000000000000000210200000000000010000000000003000000000e10200000000021020000000000001000000000000100000000000000000000000002000000000000100000000000010000000000003000000000000400000531092020000000000002
  | 6, 5 => 0x30000000000003000000000000000000000000030000000000004000000000000100000000000010000000000002000000000000000000000000000000000048102000000000000300000000000020000000000004000000000000200000000000030000000012102000000000000300000000c8102000000000000100000000000010000000000001000000010910200000000000010000000108100000000000000200000001091020000000000001000000010910200000000000010000000000000
  | 6, 6 => 0x100000000021020000000000000000000000000100000000c8102000000000000300000000000020000000000004000000000a102000000000000400000000000020000000000002000000008410200000000c81020000000000003000000000000400000000000010000000000000000000000000300000000021020000000000001000000000000400000000000000000000000000000000010810000000000000040000000000000000000010c1020000000000001000000000000100000000000010000000000000
  | 6, 7 => 0x2000000000000300000000000000000000000001000000000000400000000121020000000000000000000000000100000000481020000000002102000000010c102000000000000300000000000040000000000002000000000000400000000000040000000000000000000000000200000000c8101000000000000200000000000020000000000004000000000000300000000000040000000000003000000000000400000000c810200000000000000000000000004000000000000000000000000040000000000002
  | 6, 8 => 0x100000000061020000000000001000000000000200000000000010000000000000000000000610200000000000010000000000001000000000610200000000000040000000000002000000001210200000000000000000000000002000000000000100000000000010000000012102000000000000200000000d0102000000000000100000000000010000000000000000000000000100000000000040000000000004000000000000000000000000020000000000003000000000000100000000000030000000009102
  | 6, 9 => 0x610200000000000010000000006102000000000a1020000000000003
  | 7, 0 => 0x300000000000020000000000003000000000000100000000000030000000000001000000000000000000000000020000000000004000000000000200000000000040000000006102000000000000100000000000040000000000003000000000000200000000000020000000000000000000000000200000000121020000000000001000000000a1020000000000004000000000000300000000000010000000000002000000000000300000000061020000000000000000000000000200000000000030000000000001
  | 7, 1 => 0x400000000000000000000000002000000000000400000000000030000000000000000000000a1020000000000001000000000000100000000000030000000000000000000000e102000000000210200000000000010000000000003000000000000000000000000020000000000000000000000e1020000000000004000000000210200000000000020000000000004000000000000000000000000000000000000004000000000000200000000021020000000000002000000000000100000000000010000000000001
  | 7, 2 => 0x2000000000000200000000000030000000006102000000000000100000000000040000000000001000000000000000000000000020000000000002000000000000100000000000020000000000001000000001210200000000000010000000000003000000000000200000000000030000000000004000000000000200000000000020000000000004000000000000200000000000020000000000002000000000000100000000000030000000000002000000000000200000000000020000000000002
  | 7, 3 => 0x4000000010c10200000000000040000000012102000000000000100000000000020000000000004000000000000400000000000020000000000002000000000000300000000000040000000000002000000000000400000000000040000000000003000000000000300000000000020000000000001000000001210200000000000020000000000001000000000e102000000000000000000000000020000000000001000000000000300000000000000000000000001000000000000100000000000030000000000002
  | 7, 4 => 0x1000000000000300000000000010000000000003000000000000400000000000030000000000001000000000000000000000000010000000000001000000000000200000000021020000000000002000000008410200000000000010000000000002000000000000300000000000000000000000000000000000000200000000000020000000000004000000000a102000000000000300000000000030000000000003000000000610200000000000030000000000000000000000000400000000000010000000000003
  | 7, 5 => 0x100000000061020000000002102000000000000200000000000030000000000003000000000000200000000000030000000000002000000000000200000000000040000000000000000000000000200000000121020000000006102000000000000300000000000040000000000000000000000000400000000000020000000000002000000000000400000000000020000000012102000000000e10200000000000020000000000001000000000000400000000000040000000000001000000000a1020000000000003
  | 7, 6 => 0x200000000000000000000000001000000000a102000000000000000000000000000000000000000000000000000400000000000020000000000001000000000000000000000000020000000000002000000000a102000000000000300000000000030000000000002000000000000100000000000040000000000001000000000e10200000000000020000000000003000000000000000000000000030000000000004000000000000200000000000010000000000003000000000000000000000000000000000000002
  | 7, 7 => 0x100000000000040000000000002000000000000100000000000020000000000001000000000000300000000000020000000000002000000000000000000000000010000000000000000000000000300000000000040000000000001000000000000200000000000000000000000002000000000000200000000000020000000000002000000008110200000000000000000000000002000000000000300000000000020000000000000000000000a1020000000000002000000000000400000000000020000000000002
  | 7, 8 => 0x200000000000030000000000002000000000000100000000000020000000000001000000000000300000000000020000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000002000000000e1020000000000002000000000000300000000000000000000000002000000000000300000000000000000000000004000000000000100000000000040000000000004000000000e10200000000021020000000000002
  | 7, 9 => 0x20000000000000000000000000400000000000010000000000004000000000000200000000000030000000000001000000000000000000000c81020000000000003000000000000200000000000020000000000002000000000000300000000000000000000006102000000000210200000000000020000000000004000000010910200000000000030000000000002000000000000000000000000000000000000002000000000000400000000000030000000000002000000000000100000000121020000000000002
  | 7, 10 => 0x100000000000030000000000002
  | 8, 0 => 0x200000000000020000000000002000000000000200000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 352 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 380 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 380 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17215265387877812360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_77310__k10_aux

end Donor0

namespace Donor1

namespace PEqualNP.Outside.V_meta_77271__k9

namespace Cert0
section

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def fn (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def rows : List ℕ := [0,1,2,3,4,5,6,7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def F : List (List ℕ) := enc2 3 3 (rowFun 3 fn) rows

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw_0 : List Nat := [
0x10b000000000ac000002a0a42809c2609400090000000000000000000000008c0000000088210000000000080000000007c000781d07000000000001b00000000000000006800000190601705800000000000000000054000001404c0000012000000441003c000000e0000000000034000300b0280902007018050100300801,
0x10000011c00000000000011800000000000011400110431080000000000000000000000000410000010000000000fc00000000003e0000000000000000f43c000000ec000003a00000000000000000039000000e0000dc00000360003500000000000d0000cc00000000c8000c4300bc0000000000000b8000002d0000000000,
0x100065190630000000000188000006100000000000000000060000000000017c000005e000000005d00000170000000016c00000000005a0000016400000001600000000000570000015800000000000015400150000000000000000000000014c52144001404f00000138001344c0004b000000000012800000001240012000,
0x1000000007e00000000001f4001f07b00000000001e879000000000000000000781dc0000000000761d4001d000000731c80000000000000000000000000000000000000000001c4700000000000000001bc6e0006d000001b000000000006b00000000001a8001a40000000000001a067000000000000000000001980000000,
0x1000000000028ca200000000a100000000a027c9e0000027400000002709b000000000026899260000009700000258000000025494000000000024c922440000000000000009023c8e000000008d2300022c8a2240000088000000008700000000000000000000000000008621484000000000020c002088100000000002007f,
0x1364d835c0000000000d635400350000000000000000d3348d1340cf338cd330cb0000000000000ca324c80000031cc6314c430c00000c2304c02fcbe000002f4bc2ecba000002e4b82dcb6000002d4b4000b300000000b200000000002c400000002c000000002bcae000002b4ac000002acaa000002a4a829ca6294a400000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a0e70000000000000000000000000000000000039800000000000000000000000000000000000e5390000000038c00388e100000380df3780000000000dd000000000000000000dc36cda,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_P_0 : List Nat := [
0x1740f42c70c3a400738f32c30c3a400730f22bf0c3a40072cf12b70c3a400720f02af0c3a40071cef2a70c3a400714ee29f0c3a40070ced2ffc33a000534ec2fbc33a000334eb2f7c33a00011cea2cfc33a000c30e9297082918218f0b298062d1a21d30d29f82300262e1c222fa2304462f3032a3052ab072b30f2b800f0ce8,
0x13adc33b4473a9cb3c5c83c14d3b000e8cf7014c5094c338242230480084326c45248c7356cd172c6158cb310c930b82301433d4cd3adc33b4473a9cc3c9c73bfc33a000e8d453d88c90c24120023080510c9f1148f31cd4314d3b3c5eb105432cc4324c2e08c070ced11cea334eb738f3714eef0ce8003a350cf52cb0c3a400,
0x1a887288871e8cf74acfa2acf9001a30a0233f40749c524945148c504acfa00128ac0fc0214936947365453614335cca3714d3b3c33a3a33dc00528fb2efa33dc004acfa2eba33dc002acf92e7a33dc0009cf8014c7098c5384c338242230480084526443252ca16ac916146021453d9433d54930cc93094b314cb31382300cd,
0x1294de28cdd2acf900122499242a029400870a0d28c023e8cf7001916c5292a4ff348a8011283f0a7084a5070a306eb121a2d20a291f024004233f5b10e9ad0d9a90c4293925128e4d27649259a20a44836fa33dcab3e4273e1d03d1cc3c9c83c3c33a14a3ec0090ccb3f8d24a0072a00449c434944248c4129c172941628c15,
0x1090012080308c8421ce6214e58bc228901901cb5224b6e0cc26202f920936b85fb389f714ee528fb09cf8738f3720f0000c960c434a0a80a0a34080428c222942029c1d8b8848b0808a07a088010a5002a4ff094734944a49c4748c4da8844ab04caa048ab84f2acf909cf800183689896a58d6b58f6bd916c5294040429cdf,
0x130c243142531c2671cef528fb09cf8334eb70ced720f0730f2738f3740f40024310ca80a0a54140641c3c4143ba08620100000c6140cc680c096082701cb5424b7e0cc23200532cfe30c243142531c26334eb0024302083410032140f20c0e0008821a0840c2b610659148d01000b10550246a00c61690768200e8100c80c09,
0x13edc33b5c83c1cc3c9ce3cdd03d00090c432a028418000146600c618180d80c0a2100320d040246a8210361c2d91c90b1857698780900108c8021ce78b4208981a01cb5224b6e0cc24a5016c060b40a264039940a16b85fb389f638389389e6b05db309b630359309a6a059b20946202f9209368c53b0c88608273200532cfe,
0x10014890d08010a705ca5058a3056221d428419a314ec3220ab3e54a3edc33b40090c432a10701d273392533523330a6010a5414a340929405b0182d0289900e650285ae17ece27d8e0e24e279ac176cc26d8c0d64c269a8166c8251880be4824da314ec32218209cc8014cb3f8c3090c5094c70992b3eba33dcab3e4cd3ad4a,
0x1528fb738f3730f2720f0e8cf74acfa000ca2a4434240749cd1494d048ccf2a1074a5016c060640396b85f638386b05d630356a0596202f68c53b40a2940a1b389f9389eb309b9309ab209492093b0c8810802124e2608273200532cfe1148931c263142530c244acfae8cf7528fb740f4738f3730f2720f070ced11cea334eb,
0x188d0b0a182060c8016221d4c70c8c50b0c30a9a314e4b262472464523ac32284400843424283492801d27345253412333ccb36c49230cd3ad4a3edcb3c5c73bdc53b9c33b4473aba33dd2b3ebc33a000908a94282f6241e320058a47d30c37314346a05931c2e9389e9309ab2094920930a0d24a00749cd1494d048ccf334eb,
0x100c700146583c148100c208032150d0246a21c10001896358f01888611868250e000031b40519a0d04e060340063406618082150d010a7084a5070a306e2d20e291f5ac175a8166cc26ec8250420084522ac214da21d4492322342ca9428ab3e54a3edcc3c9c83c0473a9c33b400908294300429c172941628c152acf9000a8,
0x127cab3e54a3edce3cdcc3c9c83c0002a04308d12156c5235a41de440aea41158443987441880be4824d8c0d64c2698e0e24e278892db833094a3edc53b9ce3cdcc3c9c83c00010cc901a094a4254445769879b1c90a98469182d528fb71cef000433252909587440c94180602464414c840cc780c0b424b700182e088743c00,
0x10024210d1501d2733925335233312b3eba33dc000a12829d1419404001850ac031c2452360f05204032c41548200da41d885396240658e0e24e278091a9880be4824d294460840c892db83309c53b94a3edc83c1ce3cc002a043324062182528d13010a3088a5080a70762e2122c202281e9a8166c8251ac176cc26dae17ece,
0x161c2d6a87f91c90aa849b18574980769878494cb48cca8981a2900429d1428d134a5110900108d120246a8210321d0f424b7224b601c6363838630356202fe0cc260c283200530c373143431c2e9389e9309a9209332cdb1248c2a50a0a50c72cf1528fb71cef4acfae8cf72acf909cf8334eb738f3730f2720f0f0ce870ced,
0x145449230cd3adcb3c5c33b4473a94a3efc33a1c53b9c73bc009098f20d17010a707ca5068a30662b1fa271e2251d8a9429a5156c523da715ec7249ab16ecb264440084345449230ab3e54a3edcb3c5c33b4473a9c73bdc53b800908254580641c3f4143da2c6ba1c670100000c7040cc683c1462c332080392c972150db285b,
0x101c63224b621d0fe0cc260c28320053142c91c9130c2a9148e32cdb31c3292c981100210d151248c08801095160a50c528fb730f2738f309cf8334eb72cf170ced11ceaf0ce8714ee71cef0024228d18000031c005194091920f0520403203025850ac0718d830a0c8014c50b247244c30aa45238cb36cc70ca4b2604400843,
0x12062c201ac176cc2724d0d4a9428c8014c50b247244c30aa45238cb36cc70ca4b260440084345449230220042545829430a3460ab3e54a3edcc3c8273e0cd3adcb3c5c33b4473abc33a1c53b9c73bc009098c4645d6b481b309cab44b934356350d024644a0e580c0a2100320d1763838938a0b3c5f6bc848bc222a50a61c2d,
0x10146540cc663d178100c208032150d2a50a6142b61c2d01c63224b6424b721d0fe0cc260c28320053142c91c9130c2a9148e32cdb31c3292c981100210d151248c08801095160a50c28d1863119528fb4acfa720f0e8cf72acf9738f309cf8334eb72cf170ced11ceaf0ce8714ee71cef002420211a450a60112912ca5082ac,
0x120c128286c8346f0211a6311921d0f224b662c33e0cc260c283200531c323142c30c2a92c9891c919148e1100210d1532cdb1248c334eb72cf171cef714ee11ceaf0ce8528fb70ced0024246c7baa4476a05949807b2095494cb9242f290046246829d14a243e4a44e48c4d41806ab885414406b85fa306eb38a00080093c38,
0x112124002494a4b7e0d22001094a0b6e0d220008949cb5e0d2200007498e3121243212100009494d652120f0ce83212100048490279091b321210018248cc3521200038348805334eb31d1e32d1f30d1c3151d000c8485089091b00148480fe9091b000cb47c269091b000c7478259091b000c5474249091b000c34700321411,
0x11858248e034c0024c4004c80001d26025250152f000024c40a2112e002034c0696252b8212d000054bc032252720d2a21d2c000844b9032252721d2c002084b40641cc9414c840cc742528e0d2202525000874b0303212192529001894ad049091b02525000834a896720f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 10 c_P (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 3 3 fn rows (by decide) unsat
end
end Cert0

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open BatchElim

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map normGate with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact normGate_nok g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(wiresFrom gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,wiresFrom_norm,← hev x];rfl
 set acc:=elim n gs (initStats n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [ofFn_snoc]
   exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
 have hval:∀ y:Fin n->Bool,
     statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=elim_len_lt n n gs (initStats n b,[]) hnok (by simp [initStats])
         ⟨b,getD_snoc_len _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,elim_getD n n _ gs _ (by simp [initStats])] at hst
         have hb:(initStats n b).getD n (Sum.inl false)=Sum.inl b :=
           getD_snoc_len _ _ _ _ (by simp)
         rw [show ((initStats n b,([]:List Gate))).1=initStats n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=supp_noread n gs (inputSupps (n+1)) hread (inputSupps_noread n) C.output hout
       have hag:=(agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (agree_inputs _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,elim_ok n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=relabel_size (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=relabel_size (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=relabel_size (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=gate_elim_two n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=relabel_size (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def tableFn (n a : ℕ) (x : Fin n → Bool) : Bool := a.testBit (tableIndex x)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def assignment (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val
private theorem allRows3 {P : (Fin 3 → Bool) → Prop}
    (h : ∀ a b c : Bool, P ![a,b,c]) (x : Fin 3 → Bool) : P x := by
  have hx : x = ![x 0,x 1,x 2] := by
    funext i
    fin_cases i <;> rfl
  exact hx.symm ▸ h (x 0) (x 1) (x 2)

private theorem allRows4 {P : (Fin 4 → Bool) → Prop}
    (h : ∀ a b c d : Bool, P ![a,b,c,d]) (x : Fin 4 → Bool) : P x := by
  have hx : x = ![x 0,x 1,x 2,x 3] := by
    funext i
    fin_cases i <;> rfl
  exact hx.symm ▸ h (x 0) (x 1) (x 2) (x 3)

private theorem allRows5 {P : (Fin 5 → Bool) → Prop}
    (h : ∀ a b c d e : Bool, P ![a,b,c,d,e]) (x : Fin 5 → Bool) : P x := by
  have hx : x = ![x 0,x 1,x 2,x 3,x 4] := by
    funext i
    fin_cases i <;> rfl
  exact hx.symm ▸ h (x 0) (x 1) (x 2) (x 3) (x 4)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def fn : (Fin 6 → Bool) → Bool := tableFn 6 16927037073249593480

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node0 (s : ℕ) (h : HasCircuitSize 3 (tableFn 3 232) s) : 4 ≤ s := by
  have bound := Cert0.lower s h
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node1 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 59528) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 59528 (Function.update x 2 (!x 2)) ≠ tableFn 4 59528 x :=
    ⟨(assignment 4 9), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 59528 (Function.update x 2 true) ≠ tableFn 4 59528 (Function.update y 2 true) := ⟨(assignment 4 4), (assignment 4 7), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 59528) 2 true s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 59528 (Function.update (x ∘ ![0, 1, 0, 2]) 2 true) =
        tableFn 3 232 x := by
    apply allRows3
    decide +kernel
  have lifted := relabel_size (![0, 1, 0, 2] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 59528 (Function.update (x ∘ ![0, 1, 0, 2]) 2 true)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node2 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 60136) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 60136 (Function.update x 3 (!x 3)) ≠ tableFn 4 60136 x :=
    ⟨(assignment 4 1), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 60136 (Function.update x 3 false) ≠ tableFn 4 60136 (Function.update y 3 false) := ⟨(assignment 4 0), (assignment 4 3), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 60136) 3 false s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 60136 (Function.update (x ∘ ![0, 1, 2, 0]) 3 false) =
        tableFn 3 232 x := by
    apply allRows3
    decide +kernel
  have lifted := relabel_size (![0, 1, 2, 0] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 60136 (Function.update (x ∘ ![0, 1, 2, 0]) 3 false)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node3 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 3941132424) s) : 7 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 3941132424 (Function.update x 3 (!x 3)) ≠ tableFn 5 3941132424 x :=
    ⟨(assignment 5 5), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 5 → Bool,
      tableFn 5 3941132424 (Function.update x 3 b) ≠ tableFn 5 3941132424 (Function.update y 3 b) := by
    intro b
    cases b
    · exact ⟨(assignment 5 0), (assignment 5 3), by decide⟩
    · exact ⟨(assignment 5 8), (assignment 5 11), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 4 (tableFn 5 3941132424) 3 s dep nc h
  cases b
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 3941132424 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 false) =
          tableFn 4 59528 x := by
      apply allRows4
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 0, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 59528) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 3941132424 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 false)) =
          (tableFn 4 59528) from funext link] using lifted
    have bound := node1 u small
    omega
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 3941132424 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true) =
          tableFn 4 60136 x := by
      apply allRows4
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 0, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 60136) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 3941132424 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true)) =
          (tableFn 4 60136) from funext link] using lifted
    have bound := node2 u small
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node4 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 60040) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 60040 (Function.update x 2 (!x 2)) ≠ tableFn 4 60040 x :=
    ⟨(assignment 4 10), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 60040 (Function.update x 2 true) ≠ tableFn 4 60040 (Function.update y 2 true) := ⟨(assignment 4 4), (assignment 4 7), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 60040) 2 true s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 60040 (Function.update (x ∘ ![0, 1, 0, 2]) 2 true) =
        tableFn 3 232 x := by
    apply allRows3
    decide +kernel
  have lifted := relabel_size (![0, 1, 0, 2] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 60040 (Function.update (x ∘ ![0, 1, 0, 2]) 2 true)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node5 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 3941132936) s) : 7 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 3941132936 (Function.update x 4 (!x 4)) ≠ tableFn 5 3941132936 x :=
    ⟨(assignment 5 5), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 5 → Bool,
      tableFn 5 3941132936 (Function.update x 4 b) ≠ tableFn 5 3941132936 (Function.update y 4 b) := by
    intro b
    cases b
    · exact ⟨(assignment 5 0), (assignment 5 3), by decide⟩
    · exact ⟨(assignment 5 16), (assignment 5 19), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 4 (tableFn 5 3941132936) 4 s dep nc h
  cases b
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 3941132936 (Function.update (x ∘ ![0, 1, 2, 3, 0]) 4 false) =
          tableFn 4 60040 x := by
      apply allRows4
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 3, 0] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 60040) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 3941132936 (Function.update (x ∘ ![0, 1, 2, 3, 0]) 4 false)) =
          (tableFn 4 60040) from funext link] using lifted
    have bound := node4 u small
    omega
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 3941132936 (Function.update (x ∘ ![0, 1, 2, 3, 0]) 4 true) =
          tableFn 4 60136 x := by
      apply allRows4
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 3, 0] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 60136) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 3941132936 (Function.update (x ∘ ![0, 1, 2, 3, 0]) 4 true)) =
          (tableFn 4 60136) from funext link] using lifted
    have bound := node2 u small
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : ℕ) (h : HasCircuitSize 6 (tableFn 6 16927037073249593480) s) : 9 ≤ s := by
  have dep : ∃ x : Fin 6 → Bool,
      tableFn 6 16927037073249593480 (Function.update x 5 (!x 5)) ≠ tableFn 6 16927037073249593480 x :=
    ⟨(assignment 6 9), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 6 → Bool,
      tableFn 6 16927037073249593480 (Function.update x 5 b) ≠ tableFn 6 16927037073249593480 (Function.update y 5 b) := by
    intro b
    cases b
    · exact ⟨(assignment 6 0), (assignment 6 3), by decide⟩
    · exact ⟨(assignment 6 32), (assignment 6 35), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 5 (tableFn 6 16927037073249593480) 5 s dep nc h
  cases b
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 16927037073249593480 (Function.update (x ∘ ![0, 1, 2, 3, 4, 0]) 5 false) =
          tableFn 5 3941132424 x := by
      apply allRows5
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 3, 4, 0] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 3941132424) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 16927037073249593480 (Function.update (x ∘ ![0, 1, 2, 3, 4, 0]) 5 false)) =
          (tableFn 5 3941132424) from funext link] using lifted
    have bound := node3 u small
    omega
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 16927037073249593480 (Function.update (x ∘ ![0, 1, 2, 3, 4, 0]) 5 true) =
          tableFn 5 3941132936 x := by
      apply allRows5
      decide +kernel
    have lifted := relabel_size (![0, 1, 2, 3, 4, 0] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 3941132936) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 16927037073249593480 (Function.update (x ∘ ![0, 1, 2, 3, 4, 0]) 5 true)) =
          (tableFn 5 3941132936) from funext link] using lifted
    have bound := node5 u small
    omega

end PEqualNP.Outside.V_meta_77271__k9

end Donor1

open PEqualNP.MetaComplexity
open BatchElim Pivot109931Dual

private def inputBits (n row : ℕ) (i : Fin n) : Bool := row.testBit i.val

private theorem eq6_rows {f g : (Fin 6 → Bool) → Bool}
    (h : ∀ a b c d e k : Bool, f ![a,b,c,d,e,k] = g ![a,b,c,d,e,k]) : f = g := by
  funext x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem floor_6_18446720713260793856 (s : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720713260793856 : ℕ).testBit (tableIndex x)) s) : 10 ≤ s := by
  let p : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]
  let f := (fun x : Fin 6 → Bool => (18446720713260793856 : ℕ).testBit (tableIndex x))
  have relabeled := relabel_size p f s h
  have same : (fun x : Fin 6 → Bool => f (x ∘ p)) = (fun x : Fin 6 → Bool => (17215265387877812360 : ℕ).testBit (tableIndex x)) := by
    apply eq6_rows
    dsimp only [f, p]
    decide +kernel
  rw [same] at relabeled
  exact Donor0.PEqualNP.Outside.V_meta_77310__k10_aux.lower s relabeled

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem floor_6_18446743803004977152 (s : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803004977152 : ℕ).testBit (tableIndex x)) s) : 9 ≤ s := by
  let p : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]
  let f := (fun x : Fin 6 → Bool => (18446743803004977152 : ℕ).testBit (tableIndex x))
  have relabeled := relabel_size p f s h
  have dualized := dual_size (fun x : Fin 6 → Bool => f (x ∘ p))
    ⟨inputBits 6 3, by decide +kernel⟩ s relabeled
  have same : (fun x : Fin 6 → Bool => !(f ((fun i : Fin 6 => !x i) ∘ p))) = (fun x : Fin 6 → Bool => (16927037073249593480 : ℕ).testBit (tableIndex x)) := by
    apply eq6_rows
    dsimp only [f, p]
    decide +kernel
  rw [same] at dualized
  exact Donor1.PEqualNP.Outside.V_meta_77271__k9.lower s dualized

namespace Pivot109931

theorem cofactorLower : GoalLower := by
  intro hi t h
  cases hi
  · exact floor_6_18446720713260793856 t h
  · exact floor_6_18446743803004977152 t h

end Pivot109931

namespace Pivot109931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def highInputs : List Nat := inputWords.map Prod.snd

def HighFresh (stock : List Nat) (z : Nat) : Prop :=
  z ≠ 0 ∧ z ≠ mask ∧ ∀ a ∈ stock, z ≠ a

def highBin (conj : Bool) (a b : Nat) : Nat :=
  if conj then a &&& b else a ||| b

inductive HighRun : Nat → List Nat → Prop
  | done : HighRun 0 [goal.2]
  | perm {t xs ys} : xs.Perm ys → HighRun t xs → HighRun t ys
  | one {t a r} (save : Bool) :
      HighFresh (a :: r) (a ^^^ mask) →
      HighRun t ((a ^^^ mask) :: kept save a r) →
      HighRun (t + 1) (a :: r)
  | two {t a b r} (conj ka kb : Bool) :
      HighFresh (a :: b :: r) (highBin conj a b) →
      HighRun t (highBin conj a b :: kept ka a (kept kb b r)) →
      HighRun (t + 1) (a :: b :: r)

inductive HighReach : Nat → List Nat → Prop
  | root : HighReach 0 highInputs
  | perm {t xs ys} : xs.Perm ys → HighReach t xs → HighReach t ys
  | one {t a r} (save : Bool) :
      HighFresh (a :: r) (a ^^^ mask) →
      HighReach t (a :: r) →
      HighReach (t + 1) ((a ^^^ mask) :: kept save a r)
  | two {t a b r} (conj ka kb : Bool) :
      HighFresh (a :: b :: r) (highBin conj a b) →
      HighReach t (a :: b :: r) →
      HighReach (t + 1) (highBin conj a b :: kept ka a (kept kb b r))

inductive HighOp
  | neg (a : Nat)
  | bin (conj : Bool) (a b : Nat)

inductive HighStep : HighOp → List Nat → List Nat → Prop
  | one {a r xs ys} (save : Bool) :
      xs.Perm (a :: r) →
      ((a ^^^ mask) :: kept save a r).Perm ys →
      HighFresh (a :: r) (a ^^^ mask) →
      HighStep (.neg a) xs ys
  | two {a b r xs ys} (conj ka kb : Bool) :
      xs.Perm (a :: b :: r) →
      (highBin conj a b :: kept ka a (kept kb b r)).Perm ys →
      HighFresh (a :: b :: r) (highBin conj a b) →
      HighStep (.bin conj a b) xs ys

def HighChoice (op : HighOp) (cost : Nat) (xs ys : List Nat) : Prop :=
  (cost = 0 ∧ xs = ys) ∨ (cost = 1 ∧ HighStep op xs ys)

theorem HighChoice.cost_bound {op cost xs ys} (h : HighChoice op cost xs ys) :
    cost ≤ 1 := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem HighChoice.run {op cost xs ys n} (h : HighChoice op cost xs ys) (r : HighRun n ys) :
    HighRun (n + cost) xs := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
  · simpa using r
  cases h with
  | one save pre post fresh => exact .perm pre.symm (.one save fresh (.perm post.symm r))
  | two conj ka kb pre post fresh => exact .perm pre.symm (.two conj ka kb fresh (.perm post.symm r))

theorem HighChoice.reach {op cost xs ys n} (h : HighChoice op cost xs ys)
    (r : HighReach n xs) : HighReach (n + cost) ys := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
  · simpa using r
  cases h with
  | one save pre post fresh => exact .perm post (.one save fresh (.perm pre r))
  | two conj ka kb pre post fresh => exact .perm post (.two conj ka kb fresh (.perm pre r))

def HighAdequate (stock : List Word) (zs : List Nat) : Prop :=
  zs.Nodup ∧ zs ⊆ stock.map Prod.snd

inductive ProjectedRun (accept : Nat → List Nat → Prop) :
    Nat → Bool → List Word → Nat → List Nat → Prop
  | done : accept 0 [goal.2] → ProjectedRun accept 0 false [goal] 0 [goal.2]
  | perm {t p ws ws' n zs} : ws.Perm ws' →
      ProjectedRun accept t p ws n zs → ProjectedRun accept t p ws' n zs
  | one {t p a r n zs zs' d} (save : Bool) :
      Novel mask goal t p false (a :: r) (unary mask a) →
      HighChoice (.neg a.2) d zs zs' →
      HighAdequate (a :: r) zs → accept (n + d) zs →
      ProjectedRun accept t p (unary mask a :: kept save a r) n zs' →
      ProjectedRun accept (t + 1) p (a :: r) (n + d) zs
  | two {t p a b r n zs zs' d} (conj ka kb : Bool) :
      Novel mask goal t p false (a :: b :: r) (binary conj a b) →
      HighChoice (.bin conj a.2 b.2) d zs zs' →
      HighAdequate (a :: b :: r) zs → accept (n + d) zs →
      ProjectedRun accept t p (binary conj a b :: kept ka a (kept kb b r)) n zs' →
      ProjectedRun accept (t + 1) p (a :: b :: r) (n + d) zs
  | pivot {t h k r n zs} (kh kk : Bool) :
      PivotRows goal h k →
      Novel mask goal t false true (h :: k :: r) (mix h k) →
      HighAdequate (h :: k :: r) zs → accept n zs →
      ProjectedRun accept t false (mix h k :: kept kh h (kept kk k r)) n zs →
      ProjectedRun accept (t + 2) true (h :: k :: r) n zs

theorem ProjectedRun.run {accept t p ws n zs} (h : ProjectedRun accept t p ws n zs) :
    HighRun n zs := by
  induction h with
  | done => exact .done
  | perm _ _ ih => exact ih
  | one _ _ step _ _ _ ih => exact step.run ih
  | two _ _ _ _ step _ _ _ ih => exact step.run ih
  | pivot _ _ _ _ _ _ _ ih => exact ih

theorem ProjectedRun.accepted {accept t p ws n zs} (h : ProjectedRun accept t p ws n zs) :
    accept n zs := by
  induction h with
  | done ha => exact ha
  | perm _ _ ih => exact ih
  | one _ _ _ _ ha _ _ => exact ha
  | two _ _ _ _ _ _ ha _ _ => exact ha
  | pivot _ _ _ _ _ ha _ _ => exact ha

theorem ProjectedRun.adequate {accept t p ws n zs} (h : ProjectedRun accept t p ws n zs) :
    HighAdequate ws zs := by
  induction h with
  | done => exact ⟨by simp, List.Subset.refl _⟩
  | perm hp _ ih => exact ⟨ih.1, fun _ h => (hp.map Prod.snd).mem_iff.1 (ih.2 h)⟩
  | one _ _ _ ha _ _ _ => exact ha
  | two _ _ _ _ _ ha _ _ _ => exact ha
  | pivot _ _ _ _ ha _ _ _ => exact ha

theorem ProjectedRun.bounds {accept t p ws n zs} (h : ProjectedRun accept t p ws n zs) :
    (p = true → 2 ≤ t) ∧ n ≤ remaining true t p := by
  induction h with
  | done => simp [remaining]
  | perm _ _ ih => exact ih
  | @one t p a r n zs zs' d _ _ step _ _ _ ih =>
    have hd := step.cost_bound
    cases p <;> simp [remaining, credit] at ih ⊢ <;> omega
  | @two t p a b r n zs zs' d _ _ _ _ step _ _ _ ih =>
    have hd := step.cost_bound
    cases p <;> simp [remaining, credit] at ih ⊢ <;> omega
  | pivot _ _ _ _ _ _ _ ih => simpa [remaining, credit] using ih.2

theorem ProjectedRun.tight_step {accept t p ws n zs xs op d}
    (child : ProjectedRun accept t p ws n zs) (hop : HighChoice op d xs zs)
    (tight : n + d = remaining true (t + 1) p) :
    d = 1 ∧ n = remaining true t p := by
  have bounds := child.bounds
  have hd := hop.cost_bound
  cases p <;> simp [remaining, credit] at tight bounds ⊢ <;> omega

theorem HighChoice.of_cost_one {op xs ys} (h : HighChoice op 1 xs ys) :
    HighStep op xs ys := by
  rcases h with ⟨impossible, _⟩ | ⟨_, step⟩
  · omega
  · exact step

private theorem kept_subset (save : Bool) (a : Nat) (r : List Nat) :
    kept save a r ⊆ a :: r := by
  intro x h
  rcases (BatchElim.mem_kept save a x r).1 h with ⟨_, rfl⟩ | hx
  · simp
  · exact List.mem_cons_of_mem _ hx

private theorem restore (a : Nat) (rs : List Nat) :
    kept (decide (a ∈ rs)) a (rs.erase a) |>.Perm rs := by
  by_cases h : a ∈ rs
  · simpa [kept, h] using (List.perm_cons_erase h).symm
  · have eq : rs.erase a = rs := List.erase_of_not_mem h
    simp [kept, h, eq]

private theorem kept_perm {xs ys : List Nat} (h : xs.Perm ys) (save : Bool) (a : Nat) :
    (kept save a xs).Perm (kept save a ys) := by
  cases save
  · exact h
  · exact h.cons a

private theorem high_fresh {t p ws w} (h : Novel mask goal t p false ws w) :
    HighFresh (ws.map Prod.snd) w.2 := by
  obtain ⟨h0, hm, hn⟩ := h.2.2.2.1 rfl
  refine ⟨h0, hm, ?_⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
  exact hn a ha

private theorem fresh_subset {ws rs : List Nat} {w : Nat} (h : HighFresh ws w)
    (sub : rs ⊆ ws) : HighFresh rs w :=
  ⟨h.1, h.2.1, fun _ hm => h.2.2 _ (sub hm)⟩

private theorem adequate_one (a : Word) (r : List Word) (save : Bool) (zs : List Nat)
    (fresh : HighFresh (a.2 :: r.map Prod.snd) (a.2 ^^^ mask))
    (adequate : HighAdequate (unary mask a :: kept save a r) zs) :
    ∃ xs d, HighAdequate (a :: r) xs ∧ HighChoice (.neg a.2) d xs zs := by
  obtain ⟨nd, sub⟩ := adequate
  simp only [List.map_cons, map_kept, unary] at sub
  let z := a.2 ^^^ mask
  by_cases hz : z ∈ zs
  · let rest := zs.erase z
    have ndRest : rest.Nodup := nd.erase z
    have subRest : rest ⊆ a.2 :: r.map Prod.snd := by
      intro v hv
      obtain ⟨hne, hm⟩ := nd.mem_erase_iff.1 hv
      exact kept_subset save a.2 (r.map Prod.snd) ((List.mem_cons.1 (sub hm)).resolve_left hne)
    let tail := rest.erase a.2
    have ndXs : (a.2 :: tail).Nodup := List.nodup_cons.2
      ⟨ndRest.not_mem_erase, ndRest.erase a.2⟩
    have subXs : a.2 :: tail ⊆ a.2 :: r.map Prod.snd := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact subRest (List.erase_subset hv)
    have post := (List.Perm.cons z (restore a.2 rest)).trans (List.perm_cons_erase hz).symm
    exact ⟨a.2 :: tail, 1, ⟨ndXs, subXs⟩,
      Or.inr ⟨rfl, .one (decide (a.2 ∈ rest)) (List.Perm.refl _) post (fresh_subset fresh subXs)⟩⟩
  · refine ⟨zs, 0, ⟨nd, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    intro v hv
    apply kept_subset save a.2 (r.map Prod.snd)
    exact (List.mem_cons.1 (sub hv)).resolve_left (fun he => hz (by simpa only [z, ← he] using hv))

private theorem adequate_two (a b : Word) (r : List Word) (conj ka kb : Bool) (zs : List Nat)
    (fresh : HighFresh (a.2 :: b.2 :: r.map Prod.snd) (highBin conj a.2 b.2))
    (adequate : HighAdequate (binary conj a b :: kept ka a (kept kb b r)) zs) :
    ∃ xs d, HighAdequate (a :: b :: r) xs ∧ HighChoice (.bin conj a.2 b.2) d xs zs := by
  obtain ⟨nd, sub⟩ := adequate
  have out : (binary conj a b).2 = highBin conj a.2 b.2 := by cases conj <;> rfl
  simp only [List.map_cons, map_kept, out] at sub
  let z := highBin conj a.2 b.2
  have hab : a.2 ≠ b.2 := by
    intro equal
    have hz := fresh.2.2 a.2 (by simp)
    apply hz
    rw [← equal]
    cases conj <;> simp [highBin]
  have pooled : kept ka a.2 (kept kb b.2 (r.map Prod.snd)) ⊆ a.2 :: b.2 :: r.map Prod.snd := by
    intro v hv
    rcases (BatchElim.mem_kept ka a.2 v _).1 hv with ⟨_, rfl⟩ | hv
    · simp
    · exact List.mem_cons_of_mem _ (kept_subset kb b.2 _ hv)
  by_cases hz : z ∈ zs
  · let rest := zs.erase z
    have ndRest : rest.Nodup := nd.erase z
    have subRest : rest ⊆ a.2 :: b.2 :: r.map Prod.snd := by
      intro v hv
      obtain ⟨hne, hm⟩ := nd.mem_erase_iff.1 hv
      exact pooled ((List.mem_cons.1 (sub hm)).resolve_left hne)
    let semi := rest.erase a.2
    let tail := semi.erase b.2
    have ndSemi : semi.Nodup := ndRest.erase a.2
    have ndXs : (a.2 :: b.2 :: tail).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨ndSemi.not_mem_erase, ndSemi.erase b.2⟩⟩
      intro hv
      rcases List.mem_cons.1 hv with he | hm
      · exact hab he
      · exact ndRest.not_mem_erase (List.erase_subset hm)
    have subXs : a.2 :: b.2 :: tail ⊆ a.2 :: b.2 :: r.map Prod.snd := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact subRest (List.erase_subset (List.erase_subset hv))
    have post := (kept_perm (restore b.2 semi) (decide (a.2 ∈ rest)) a.2).trans
      (restore a.2 rest)
    exact ⟨a.2 :: b.2 :: tail, 1, ⟨ndXs, subXs⟩,
      Or.inr ⟨rfl, .two conj (decide (a.2 ∈ rest)) (decide (b.2 ∈ semi)) (List.Perm.refl _)
        ((List.Perm.cons z post).trans (List.perm_cons_erase hz).symm) (fresh_subset fresh subXs)⟩⟩
  · refine ⟨zs, 0, ⟨nd, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    intro v hv
    exact pooled ((List.mem_cons.1 (sub hv)).resolve_left (fun he => hz (by simpa only [z, ← he] using hv)))

private theorem adequate_pivot (h k : Word) (r : List Word) (kh kk : Bool) (zs : List Nat)
    (adequate : HighAdequate (mix h k :: kept kh h (kept kk k r)) zs) :
    HighAdequate (h :: k :: r) zs := by
  refine ⟨adequate.1, ?_⟩
  intro z hz
  have hm := adequate.2 hz
  simp only [List.map_cons, map_kept, mix] at hm ⊢
  rcases List.mem_cons.1 hm with rfl | hm
  · simp
  rcases (BatchElim.mem_kept kh h.2 z _).1 hm with ⟨_, rfl⟩ | hm
  · simp
  · exact List.mem_cons_of_mem _ (kept_subset kk k.2 _ hm)

theorem MacroRun.highProjection {t p ws} (h : MacroRun mask goal t p ws) :
    ∃ n zs, ProjectedRun (fun _ _ => True) t p ws n zs := by
  induction h with
  | done => exact ⟨0, [goal.2], .done trivial⟩
  | perm hp _ ih =>
    obtain ⟨n, zs, proj⟩ := ih
    exact ⟨n, zs, .perm hp proj⟩
  | @one t p a r save novel _ ih =>
    obtain ⟨n, zs, proj⟩ := ih
    obtain ⟨xs, d, adequacy, hop⟩ := adequate_one a r save zs (high_fresh novel) proj.adequate
    exact ⟨n + d, xs, .one save novel hop adequacy trivial proj⟩
  | @two t p a b r conj ka kb novel _ ih =>
    obtain ⟨n, zs, proj⟩ := ih
    have out : (binary conj a b).2 = highBin conj a.2 b.2 := by cases conj <;> rfl
    have fresh := high_fresh novel
    rw [out] at fresh
    obtain ⟨xs, d, adequacy, hop⟩ := adequate_two a b r conj ka kb zs fresh proj.adequate
    exact ⟨n + d, xs, .two conj ka kb novel hop adequacy trivial proj⟩
  | @pivot t h k r kh kk rows novel _ ih =>
    obtain ⟨n, zs, proj⟩ := ih
    exact ⟨n, zs, .pivot kh kk rows novel (adequate_pivot h k r kh kk zs proj.adequate) trivial proj⟩

def HighOp.output : HighOp → Nat
  | .neg a => a ^^^ mask
  | .bin conj a b => highBin conj a b

theorem HighStep.old_mem {op xs ys z} (h : HighStep op xs ys)
    (present : z ∈ ys) (hne : z ≠ op.output) : z ∈ xs := by
  cases h with
  | one save pre post _ =>
    have hkeep := (List.mem_cons.1 (post.mem_iff.2 present)).resolve_left hne
    exact pre.mem_iff.2 (kept_subset save _ _ hkeep)
  | two conj ka kb pre post _ =>
    have hkeep := (List.mem_cons.1 (post.mem_iff.2 present)).resolve_left hne
    apply pre.mem_iff.2
    rcases (BatchElim.mem_kept ka _ _ _).1 hkeep with ⟨_, rfl⟩ | ht
    · simp
    · exact List.mem_cons_of_mem _ (kept_subset kb _ _ ht)

theorem HighStep.neg_input {a xs ys} (h : HighStep (.neg a) xs ys) : a ∈ xs := by
  cases h with
  | one _ pre _ _ => exact pre.mem_iff.2 (by simp)

theorem HighStep.bin_inputs {conj a b xs ys} (h : HighStep (.bin conj a b) xs ys) :
    a ∈ xs ∧ b ∈ xs := by
  cases h with
  | two _ _ _ pre _ _ => exact ⟨pre.mem_iff.2 (by simp), pre.mem_iff.2 (by simp)⟩

theorem ProjectedRun.high_full {good t p ws n zs} (h : ProjectedRun good t p ws n zs) :
    p = false → n = remaining true t p → ws.map Prod.snd ⊆ zs := by
  induction h with
  | done => exact fun _ _ => List.Subset.refl _
  | perm hp _ ih =>
    intro flag tight z hz
    exact ih flag tight ((hp.map Prod.snd).mem_iff.2 hz)
  | @one t p a r n zs zs' d save novel hop _ _ child ih =>
    intro flag tight z hz
    obtain ⟨paid, next⟩ := child.tight_step hop tight
    have step := HighChoice.of_cost_one (paid ▸ hop)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact step.neg_input
    have carried : z ∈ (unary mask a :: kept save a r).map Prod.snd := by
      simp only [List.map_cons, map_kept]
      exact List.mem_cons_of_mem _ ((BatchElim.mem_kept save a.2 z _).2 (.inr hz))
    have old := ih flag next carried
    have fresh := high_fresh novel
    exact step.old_mem old (Ne.symm (fresh.2.2 z (List.mem_cons_of_mem _ hz)))
  | @two t p a b r n zs zs' d conj ka kb novel hop _ _ child ih =>
    intro flag tight z hz
    obtain ⟨paid, next⟩ := child.tight_step hop tight
    have step := HighChoice.of_cost_one (paid ▸ hop)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact step.bin_inputs.1
    rcases List.mem_cons.1 hz with rfl | hz
    · exact step.bin_inputs.2
    have carried : z ∈ (binary conj a b :: kept ka a (kept kb b r)).map Prod.snd := by
      simp only [List.map_cons, map_kept]
      exact List.mem_cons_of_mem _ ((BatchElim.mem_kept ka a.2 z _).2 (.inr
        ((BatchElim.mem_kept kb b.2 z _).2 (.inr hz))))
    have old := ih flag next carried
    have fresh := high_fresh novel
    apply step.old_mem old
    have same : (HighOp.bin conj a.2 b.2).output = (binary conj a b).2 := by cases conj <;> rfl
    rw [same]
    exact Ne.symm (fresh.2.2 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | pivot _ _ _ _ _ _ _ _ => simp

theorem HighRun.finish {n : Nat} {zs : List Nat} (h : HighRun n zs)
    (price : Nat) (hs : Supply price zs) : HasCircuitSize 6 (lookupTable goal.2) (price + n) := by
  induction h generalizing price with
  | done => exact hs.program (by simp) (goal_varies true)
  | perm hp _ ih => exact ih _ (hs.weaken le_rfl (fun _ hm => hp.mem_iff.1 hm))
  | @one t a r save _ _ ih =>
    have supply := hs.not a (by simp)
    have smaller : Supply (price + 1) ((a ^^^ mask) :: kept save a r) := by
      apply supply.weaken le_rfl
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (kept_subset save a r hz)
    simpa only [Nat.add_assoc, Nat.add_comm 1 t] using ih (price + 1) smaller
  | @two t a b r conj ka kb _ _ ih =>
    have supply := hs.bin a b (by simp) (by simp) conj
    have smaller : Supply (price + 1) (highBin conj a b :: kept ka a (kept kb b r)) := by
      apply supply.weaken le_rfl
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · simp [highBin]
      rcases (BatchElim.mem_kept ka a z _).1 hz with ⟨_, rfl⟩ | hz
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (kept_subset kb b r hz))
    simpa only [Nat.add_assoc, Nat.add_comm 1 t] using ih (price + 1) smaller

theorem HighRun.agrees {t : Nat} {stock : List Nat} (h : HighRun t stock) (i j : Nat)
    (hm : mask.testBit i = mask.testBit j)
    (hs : ∀ z ∈ stock, z.testBit i = z.testBit j) : goal.2.testBit i = goal.2.testBit j := by
  induction h with
  | done => exact hs _ (by simp)
  | perm hp _ ih => exact ih (fun z hz => hs z (hp.mem_iff.1 hz))
  | @one _ a r save _ _ ih =>
    apply ih
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [Nat.testBit_xor, Nat.testBit_xor, hs a (by simp), hm]
    · exact hs z (kept_subset save a r hz)
  | @two _ a b r conj ka kb _ _ ih =>
    apply ih
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have ha := hs a (by simp)
      have hb := hs b (by simp)
      cases conj <;> simp [highBin, Nat.testBit_and, Nat.testBit_or, ha, hb]
    rcases (BatchElim.mem_kept ka a z _).1 hz with ⟨_, rfl⟩ | hz
    · exact hs _ (by simp)
    · exact hs z (List.mem_cons_of_mem _ (kept_subset kb b r hz))

private theorem high_input_list : highInputs = List.ofFn inputOf := by decide +kernel

private theorem high_input_relevance : ∀ i : Fin 6,
    goal.2.testBit (pivotWitness i) ≠ goal.2.testBit (pivotTwin i) := by decide +kernel

theorem HighRun.root_perm {t zs} (h : HighRun t zs) (nd : zs.Nodup) (sub : zs ⊆ highInputs) :
    highInputs.Perm zs := by
  refine (List.perm_ext_iff_of_nodup (by decide +kernel) nd).2 ?_
  intro w
  refine ⟨?_, fun hw => sub hw⟩
  intro hin
  rw [high_input_list] at hin
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hin
  by_contra absent
  have contradiction := h.agrees (pivotWitness i) (pivotTwin i) (input_relevant i).2.1 (by
    intro z hz
    have hzi := sub hz
    rw [high_input_list] at hzi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hzi
    exact (input_relevant i).2.2 j (fun he => absent (he ▸ hz)))
  exact high_input_relevance i contradiction

theorem HighReach.bounded {t zs} (h : HighReach t zs) :
    ∀ z ∈ zs, z < 2 ^ 64 := by
  induction h with
  | root => decide +kernel
  | perm hp _ ih => exact fun z hz => ih z (hp.mem_iff.2 hz)
  | @one t a r save _ _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Nat.xor_lt_two_pow (ih a (by simp)) (by decide)
    · exact ih z (kept_subset save a r hz)
  | @two t a b r conj ka kb _ _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have ha := ih a (by simp)
      have hb := ih b (by simp)
      cases conj
      · exact Nat.or_lt_two_pow ha hb
      · exact Nat.and_lt_two_pow a hb
    rcases (BatchElim.mem_kept ka a z _).1 hz with ⟨_, rfl⟩ | hz
    · exact ih _ (by simp)
    · exact ih z (List.mem_cons_of_mem _ (kept_subset kb b r hz))

theorem ProjectedRun.guard {old good : Nat → List Nat → Prop} {t p ws n zs}
    (h : ProjectedRun old t p ws n zs)
    (allows : ∀ used rem bank, HighReach used bank → HighRun rem bank → used + rem = 9 → good rem bank)
    {used : Nat} (reach : HighReach used zs) (total : used + n = 9) :
    ProjectedRun good t p ws n zs := by
  induction h generalizing used with
  | done => exact .done (allows used 0 [goal.2] reach .done total)
  | perm hp _ ih => exact .perm hp (ih reach total)
  | one save fresh hop adequacy _ child ih =>
    exact .one save fresh hop adequacy (allows _ _ _ reach (hop.run child.run) total)
      (ih (hop.reach reach) (by omega))
  | two conj ka kb fresh hop adequacy _ child ih =>
    exact .two conj ka kb fresh hop adequacy (allows _ _ _ reach (hop.run child.run) total)
      (ih (hop.reach reach) (by omega))
  | pivot kh kk rows fresh adequacy _ child ih =>
    exact .pivot kh kk rows fresh adequacy (allows _ _ _ reach child.run total) (ih reach total)

theorem MacroRun.highRoot {good : Nat → List Nat → Prop} (lower : GoalLower)
    (allows : ∀ used rem bank, HighReach used bank → HighRun rem bank → used + rem = 9 → good rem bank)
    (h : MacroRun mask goal 11 true inputWords) :
    ∃ zs, highInputs.Perm zs ∧ ProjectedRun good 11 true inputWords 9 zs := by
  obtain ⟨n, zs, ph⟩ := h.highProjection
  have initial : Supply 0 zs :=
    (supplyInputs true inputWords (List.Sublist.refl _)).weaken le_rfl (fun _ hz => ph.adequate.2 hz)
  have floor : 9 ≤ n := lower true _ (by simpa [project] using ph.run.finish 0 initial)
  have upper : n ≤ 9 := ph.bounds.2
  have hn : n = 9 := by omega
  subst n
  have hp := ph.run.root_perm ph.adequate.1 ph.adequate.2
  exact ⟨zs, hp, ph.guard allows (.perm hp .root) (by decide)⟩

end Pivot109931

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

def hdom : Nat := Pivot109931.mask
def hout : Nat := Pivot109931.goal.2

def hdecor (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

def hPairOK (p : Nat × Nat) : Bool :=
  hdom.testBit p.1 && hdom.testBit p.2 && !(hout &&& hdom).testBit p.1 &&
    (hout &&& hdom).testBit p.2

theorem hDomain : hdom &&& mask256 = hdom := by decide +kernel

theorem hGoal : hout &&& hdom = hout := by decide +kernel

theorem hPairFirst {ps : List (Nat × Nat)} (hh : ps.all hPairOK = true) :
    ∀ q ∈ ps.map Prod.fst, hdom.testBit q = true := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have h := List.all_eq_true.mp hh p hp
  simp only [hPairOK, Bool.and_eq_true] at h
  exact h.1.1.1

theorem hPairSecond {ps : List (Nat × Nat)} (hh : ps.all hPairOK = true) :
    ∀ q ∈ ps.map Prod.snd, hdom.testBit q = true := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have h := List.all_eq_true.mp hh p hp
  simp only [hPairOK, Bool.and_eq_true] at h
  exact h.1.1.2

theorem hproject (ps : List (Nat × Nat)) (ws : List Nat) :
    (ws.map (hdecor ps)).map Prod.fst = ws := by
  simp [List.map_map, Function.comp_def, hdecor]

def hgood (good : Nat → List (List Nat)) (t : Nat) (ws : List Nat) : Bool :=
  (good t).any (fun row => row.isPerm ws)

theorem hgood_perm {good : Nat → List (List Nat)} {t : Nat} {xs ys : List Nat}
    (p : xs.Perm ys) : hgood good t xs = hgood good t ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [hgood, List.any_eq_true, List.isPerm_iff]
  exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, he.trans p⟩,
    fun ⟨x, hx, he⟩ => ⟨x, hx, he.trans p.symm⟩⟩

theorem hopen_covers {ps : List (Nat × Nat)} (hp : ps.all hPairOK = true)
    {t : Nat} {ws : List Nat} (h : RunD hdom hout t ws) : coversP ps t ws = true := by
  have ht : RunD hdom (hout &&& hdom) t ws := hGoal.symm ▸ h
  exact coversP_ok hDomain ps hp ht

end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

def decFields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    if data = 0 then [] else
      data % 2 ^ width :: decFields width n (data / 2 ^ width)

def dataAt (arr : Array Nat) (width block i : Nat) : Nat :=
  arr[i / block]! / 2 ^ (width * (i % block)) % 2 ^ width

def hashBank (seed : Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun acc w =>
    let x := (w * seed + w / 2 ^ 24) % 65521
    acc + (x * x % 65521)) 0 % 65521

def lookupBank (ranks : Nat) (get : Nat → Nat) (code : Nat) : Nat :=
  let shift := 9 * (code / 1024)
  let packed := ranks >>> shift
  bsr get code 8 (packed % 512) (packed / 512 % 512)

def knownDead (seed : Nat) (count : Nat → Nat) (hashAt : Nat → Nat → Nat)
    (stateAt : Nat → Nat → List Nat) (hint ranks : Nat → Nat) (t : Nat) (ws : List Nat) : Bool :=
  let key := hashBank seed ws
  (hint t).testBit (key % 1024) &&
    let i := lookupBank (ranks t) (hashAt t) key
    i < count t && ws.isPerm (stateAt t i)

theorem lookupDead {seed : Nat} {count : Nat → Nat} {hashAt : Nat → Nat → Nat}
    {stateAt : Nat → Nat → List Nat} {hint ranks : Nat → Nat} {t : Nat} {ws : List Nat}
    (h : knownDead seed count hashAt stateAt hint ranks t ws = true) :
    ∃ i, i < count t ∧ ws.Perm (stateAt t i) := by
  have hh := h
  simp only [knownDead, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hh
  exact ⟨_, hh.2.1, hh.2.2⟩

def hopenCached (cut : Nat → List Nat → Bool) (pMask : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.map Prod.fst == [hout]
  | s + 1, ws => ws.length ≤ s + 2 && !cut (s + 1) (ws.map Prod.fst) &&
    nextD_cov hdom pMask s (s + 2 - ws.length) ws (hopenCached cut pMask s)

theorem hopenCached_complete {ps : List (Nat × Nat)} (hp : ps.all hPairOK = true)
    {cut : Nat → List Nat → Bool} {t : Nat} {ws : List Nat} (h : RunD hdom hout t ws)
    (hc : ∀ r ≤ t, ∀ zs, RunD hdom hout r zs → cut r zs = false) :
    hopenCached cut (maskP ps.length) t (ws.map (hdecor ps)) = true := by
  induction t generalizing ws with
  | zero =>
    rw [zero_done h rfl]
    simp [hopenCached, hdecor]
  | succ s ih =>
    simp only [hopenCached, List.length_map, Bool.and_eq_true, hproject, hc _ le_rfl ws h,
      Bool.not_false, Bool.and_true]
    refine ⟨decide_eq_true (run_len h), ?_⟩
    unfold hdecor
    rw [nextD_cov_eq, nextD_decor_eq hDomain ps (hPairFirst hp) (hPairSecond hp)]
    apply nextD_complete h s rfl ws (List.Perm.refl _)
    intro zs hz
    have hrec := ih hz (fun u hu => hc u (hu.trans (Nat.le_succ _)))
    change coversD (maskP ps.length) s (zs.map (hdecor ps)) &&
      hopenCached cut (maskP ps.length) s (zs.map (hdecor ps)) = true
    rw [show coversD (maskP ps.length) s (zs.map (hdecor ps)) =
      coversP ps s zs from coversD_eq ps s zs, hopen_covers hp hz, hrec]
    rfl

def deadCheck (cut : Nat → List Nat → Bool) (ps : List (Nat × Nat)) (w : List Nat) : Nat → Bool
  | 0 => w != [hout]
  | s + 1 => !nextD_cov hdom (maskP ps.length) s (s + 2 - w.length)
      (w.map (hdecor ps)) (hopenCached cut (maskP ps.length) s)

theorem deadCheck_sound {cut : Nat → List Nat → Bool} {ps : List (Nat × Nat)}
    (hp : ps.all hPairOK = true) {t : Nat} {w : List Nat}
    (h : deadCheck cut ps w t = true)
    (hc : ∀ r < t, ∀ zs, RunD hdom hout r zs → cut r zs = false) :
    ¬ RunD hdom hout t w := by
  intro hr
  cases t with
  | zero => simp [deadCheck, zero_done hr rfl] at h
  | succ s =>
    have he :=
        show nextD_cov hdom (maskP ps.length) s (s + 2 - w.length)
            (w.map (hdecor ps)) (hopenCached cut (maskP ps.length) s) = true from by
      unfold hdecor
      rw [nextD_cov_eq, nextD_decor_eq hDomain ps (hPairFirst hp) (hPairSecond hp)]
      apply nextD_complete hr s rfl w (List.Perm.refl _)
      intro zs hz
      have hcan := hopenCached_complete hp hz (fun r hr => hc r (Nat.lt_succ_of_le hr))
      change coversD (maskP ps.length) s (zs.map (hdecor ps)) &&
        hopenCached cut (maskP ps.length) s (zs.map (hdecor ps)) = true
      rw [show coversD (maskP ps.length) s (zs.map (hdecor ps)) =
        coversP ps s zs from coversD_eq ps s zs, hopen_covers hp hz, hcan]
      rfl
    simp [deadCheck, he] at h

theorem deadTable_sound {seed : Nat} {count : Nat → Nat} {hashAt : Nat → Nat → Nat}
    {rowAt : Nat → Nat → List Nat} {hint ranks : Nat → Nat} {ps : List (Nat × Nat)} (hp : ps.all hPairOK = true)
    (checks : ∀ t i, i < count t →
      deadCheck (knownDead seed count hashAt rowAt hint ranks) ps (rowAt t i) t = true)
    {t : Nat} {ws : List Nat} (hr : RunD hdom hout t ws) :
    knownDead seed count hashAt rowAt hint ranks t ws = false := by
  induction t using Nat.strong_induction_on generalizing ws with
  | ind t ih =>
    by_contra no
    have hyes : knownDead seed count hashAt rowAt hint ranks t ws = true := Bool.eq_true_of_not_eq_false no
    obtain ⟨i, hi, hperm⟩ := lookupDead hyes
    apply deadCheck_sound hp (checks t i hi) (fun r hr xs hx => ih r hr hx) (Run.perm hperm hr)

def knownStep (good : Nat → List (List Nat)) (ps : List (Nat × Nat))
    (cut : Nat → List Nat → Bool) (t : Nat) (ws : List Nat) : Bool :=
  !(nextD_cov hdom (maskP ps.length) t (t + 2 - ws.length)
    (ws.map (hdecor ps)) (fun zs => !hgood good t (zs.map Prod.fst) && !cut t (zs.map Prod.fst)))

theorem known_step_rule {good : Nat → List (List Nat)} {ps : List (Nat × Nat)}
    {cut : Nat → List Nat → Bool} {t : Nat} {ws : List Nat}
    (hp : ps.all hPairOK = true) (hc : knownStep good ps cut t ws = true)
    (invalid : nextD hdom (t + 2 - ws.length) ws
      (fun zs => !hgood good t zs && coversP ps t zs && !cut t zs) = true) : False := by
  have hh : nextD_cov hdom (maskP ps.length) t (t + 2 - ws.length) (ws.map (hdecor ps))
    (fun zs => !hgood good t (zs.map Prod.fst) && !cut t (zs.map Prod.fst)) = true := by
    unfold hdecor
    rw [nextD_cov_eq, nextD_decor_eq hDomain ps (hPairFirst hp) (hPairSecond hp)]
    have he : (fun zs : List Nat => coversD (maskP ps.length) t (zs.map (hdecor ps)) &&
        (!hgood good t ((zs.map (hdecor ps)).map Prod.fst) &&
          !cut t ((zs.map (hdecor ps)).map Prod.fst))) =
      (fun zs : List Nat => !hgood good t zs && coversP ps t zs && !cut t zs) := by
      funext zs
      rw [hproject, show coversD (maskP ps.length) t (zs.map (hdecor ps)) = coversP ps t zs
        from coversD_eq ps t zs]
      simp only [Bool.and_assoc]
      rw [Bool.and_left_comm]
    change nextD hdom (t + 2 - ws.length) ws
      (fun zs => coversD (maskP ps.length) t (zs.map (hdecor ps)) &&
        (!hgood good t ((zs.map (hdecor ps)).map Prod.fst) &&
          !cut t ((zs.map (hdecor ps)).map Prod.fst))) = true
    rw [he]
    exact invalid
  simp [knownStep, hh] at hc

end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

theorem exactOne {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool)
    (hf : ∀ ys, (negD dm a :: kept save a rest).Perm ys → RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept, Donor0.PEqualNP.Outside.V_meta_77310__k10_aux.kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ ((keep_perm pr save a).cons _) (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept, Donor0.PEqualNP.Outside.V_meta_77310__k10_aux.kept] at ht; simp [ht]
  | true => simp [kept, Donor0.PEqualNP.Outside.V_meta_77310__k10_aux.kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem exactTwoSorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)).Perm ys → RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ ((keep_perm (keep_perm pr kb b) ka a).cons _) (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept, Donor0.PEqualNP.Outside.V_meta_77310__k10_aux.kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

end Pivot109931.HighCert
namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

theorem unmask {a : Nat} (ha : a < 2 ^ 64) : a &&& hdom = a := by
  change a &&& (2 ^ 64 - 1) = a
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem hneg_bound {a : Nat} (ha : a < 2 ^ 64) :
    a ^^^ Pivot109931.mask < 2 ^ 64 := Nat.xor_lt_two_pow ha (by decide)

theorem hbin_bound {a b : Nat} (c : Bool) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    highBin c a b < 2 ^ 64 := by
  cases c
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ hb

theorem hneg_agree {a : Nat} (ha : a < 2 ^ 64) : negD hdom a = a ^^^ Pivot109931.mask := by
  unfold negD
  have h : (a ^^^ mask256) &&& hdom = (a &&& hdom) ^^^ (mask256 &&& hdom) :=
    Nat.and_xor_distrib_right
  rw [h, unmask ha, Nat.and_comm mask256, hDomain]
  rfl

theorem hbin_agree {a b : Nat} (c : Bool) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if c then andD hdom a b else orD hdom a b) = highBin c a b := by
  cases c
  · exact unmask (Nat.or_lt_two_pow ha hb)
  · exact unmask (Nat.and_lt_two_pow _ hb)

theorem highTransport {t : Nat} {ws : List Nat} (h : HighRun t ws)
    (hb : ∀ a ∈ ws, a < 2 ^ 64) : RunD hdom hout t ws := by
  induction h with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp (ih (fun a ha => hb a (hp.mem_iff.mp ha)))
  | @one s a r save fresh _ ih =>
    have ha := hb a (by simp)
    have eq := hneg_agree ha
    rcases fresh with ⟨hzero, hmask, hfresh⟩
    apply Run.one save (by rw [eq]; exact hzero) (by rw [eq]; exact hmask)
      (by rw [eq]; intro hh; exact hfresh _ hh rfl)
    rw [eq]
    apply ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hneg_bound ha
    · apply hb
      cases save <;> simp_all [kept] <;> tauto
  | @two s a b r conj ka kb fresh _ ih =>
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have eq := hbin_agree conj ha hbb
    rcases fresh with ⟨hzero, hmask, hfresh⟩
    apply Run.two conj ka kb (by rw [eq]; exact hzero) (by rw [eq]; exact hmask)
      (by rw [eq]; intro hh; exact hfresh _ hh rfl)
    rw [eq]
    apply ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hbin_bound conj ha hbb
    · apply hb
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto

theorem high_guard_step {gd : Nat → List (List Nat)} {ps : List (Nat × Nat)}
    {cut : Nat → List Nat → Bool} {used t : Nat} {ws zs : List Nat} {op : HighOp}
    (hp : ps.all hPairOK = true)
    (hnocut : ∀ t ws, RunD hdom hout t ws → cut t ws = false)
    (hc : knownStep gd ps cut t ws = true) (hs : HighStep op ws zs)
    (hprev : HighReach used ws) (hafter : HighReach (used + 1) zs)
    (hr : HighRun t zs) :
    hgood gd t zs = true := by
  by_contra hbad
  have hfalse : hgood gd t zs = false := Bool.eq_false_iff.mpr hbad
  let f := fun xs => !hgood gd t xs && coversP ps t xs &&
    !cut t xs
  have hvalid : ∀ w, zs.Perm w → RunD hdom hout t w → f w = true := by
    intro w perm run
    have hfg : hgood gd t w = false := (hgood_perm perm).symm.trans hfalse
    simp [f, hfg, hopen_covers hp run, hnocut _ _ run]
  apply known_step_rule hp hc
  cases hs with
  | @one a r xs ys save pre post hf =>
    have ha : a < 2 ^ 64 := hprev.bounded a (pre.mem_iff.mpr (by simp))
    have eq := hneg_agree ha
    have hrr := highTransport hr hafter.bounded
    have hrun : RunD hdom hout t (negD hdom a :: kept save a r) := by
      rw [eq]
      exact Run.perm post.symm hrr
    rcases hf with ⟨h0, hm, hd⟩
    apply exactOne (save := save) pre.symm (by rw [eq]; exact h0)
      (by rw [eq]; exact hm) (by rw [eq]; intro hh; exact hd _ hh rfl) hrun f
    intro w pw
    exact hvalid _ (post.symm.trans (by simpa only [eq] using pw))
  | @two a b r xs ys conj ka kb pre post hf =>
    have ha : a < 2 ^ 64 := hprev.bounded a (pre.mem_iff.mpr (by simp))
    have hb : b < 2 ^ 64 := hprev.bounded b (pre.mem_iff.mpr (by simp))
    have eq := hbin_agree conj ha hb
    have hrr := highTransport hr hafter.bounded
    rcases hf with ⟨h0, hm, hd⟩
    rcases le_total a b with hab | hba
    · have hrun : RunD hdom hout t
          ((if conj then andD hdom a b else orD hdom a b) :: kept ka a (kept kb b r)) := by
        rw [eq]
        exact Run.perm post.symm hrr
      apply exactTwoSorted (ka := ka) (kb := kb) hab pre.symm (by rw [eq]; exact h0)
        (by rw [eq]; exact hm) (by rw [eq]; intro hh; exact hd _ hh rfl) hrun f
      intro w pw
      exact hvalid _ (post.symm.trans (by simpa only [eq] using pw))
    · have eq' := hbin_agree conj hb ha
      have symmEq : highBin conj b a = highBin conj a b := by
        cases conj <;> simp [highBin, Nat.and_comm, Nat.or_comm]
      rw [symmEq] at eq'
      have alt : (highBin conj a b :: kept ka a (kept kb b r)).Perm
          (highBin conj a b :: kept kb b (kept ka a r)) := by
        apply List.Perm.cons
        cases ka <;> cases kb <;> simp [kept, List.Perm.swap]
      have post' : ((if conj then andD hdom b a else orD hdom b a) ::
          kept kb b (kept ka a r)).Perm zs := by
        rw [eq']
        exact alt.symm.trans post
      have hrun := Run.perm post'.symm hrr
      apply exactTwoSorted (ka := kb) (kb := ka) hba
        ((List.Perm.swap a b r).trans pre.symm) (by rw [eq']; exact h0)
        (by rw [eq']; exact hm) (by
          rw [eq']; intro hh; exact hd _ ((List.Perm.swap a b r).mem_iff.mp hh) rfl) hrun f
      intro w pw
      exact hvalid _ (post'.symm.trans pw)

end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

theorem highGood_step {gd : Nat → List (List Nat)} {cut : Nat → List Nat → Bool}
    {ps : List (Nat × Nat)} {used t : Nat} {ws zs : List Nat} {op : HighOp}
    (hp : ps.all hPairOK = true) (hnocut : ∀ t ws, RunD hdom hout t ws → cut t ws = false)
    (hcheck : (gd (t + 1)).all (knownStep gd ps cut t) = true)
    (hgoodPrev : hgood gd (t + 1) ws = true)
    (hs : HighStep op ws zs) (hprev : HighReach used ws)
    (hafter : HighReach (used + 1) zs) (hr : HighRun t zs) :
    hgood gd t zs = true := by
  obtain ⟨w, hw, hperm⟩ := List.any_eq_true.mp hgoodPrev
  have hpw : w.Perm ws := List.isPerm_iff.mp hperm
  have hsw : HighStep op w zs := by
    cases hs with
    | one save pre post hn => exact .one save (hpw.trans pre) post hn
    | two conj ka kb pre post hn => exact .two conj ka kb (hpw.trans pre) post hn
  exact high_guard_step hp hnocut (List.all_eq_true.mp hcheck w hw) hsw
    (.perm hpw.symm hprev) hafter hr

theorem highGood_induction {gd : Nat → List (List Nat)} {cut : Nat → List Nat → Bool}
    {ps : List (Nat × Nat)} (hp : ps.all hPairOK = true)
    (hnocut : ∀ t ws, RunD hdom hout t ws → cut t ws = false)
    (hcheck : ∀ t ≤ 8, (gd (t + 1)).all (knownStep gd ps cut t) = true)
    (hroot : hgood gd 9 highInputs = true) :
    ∀ used rem bank, HighReach used bank → HighRun rem bank →
      used + rem = 9 → hgood gd rem bank = true := by
  intro used rem bank reach
  induction reach generalizing rem with
  | root =>
    intro _ h
    have e : rem = 9 := by omega
    subst rem
    exact hroot
  | perm p _ ih =>
    intro h he
    rw [← hgood_perm p]
    exact ih _ (.perm p.symm h) he
  | @one used a r save fresh reach ih =>
    intro h he
    have hprev := ih (rem + 1) (.one save fresh h) (by omega)
    have hs : HighStep (.neg a) (a :: r) ((a ^^^ Pivot109931.mask) :: kept save a r) :=
      .one save (List.Perm.refl _) (List.Perm.refl _) fresh
    exact highGood_step hp hnocut (hcheck rem (by omega)) hprev hs reach
      (.one save fresh reach) h
  | @two used a b r conj ka kb fresh reach ih =>
    intro h he
    have hprev := ih (rem + 1) (.two conj ka kb fresh h) (by omega)
    have hs : HighStep (.bin conj a b) (a :: b :: r)
        (highBin conj a b :: kept ka a (kept kb b r)) :=
      .two conj ka kb (List.Perm.refl _) (List.Perm.refl _) fresh
    exact highGood_step hp hnocut (hcheck rem (by omega)) hprev hs reach
      (.two conj ka kb fresh reach) h

end Pivot109931.HighCert

namespace Pivot109931.HighCert
private def v0 : Nat := 0x8888888888888888
private def v1 : Nat := 0xaaaaaaaaaaaaaaaa
private def v2 : Nat := 0xc0c0c0c0c0c0c0c0
private def v3 : Nat := 0xcccccccccccccccc
private def v4 : Nat := 0xf0f0f0f0f0f0f0f0
private def v5 : Nat := 0xf8c00000f8c00000
private def v6 : Nat := 0xf8c0f8c0f8c0f8c0
private def v7 : Nat := 0xf8f80000f8f80000
private def v8 : Nat := 0xf8f8f8f8f8f8f8f8
private def v9 : Nat := 0xff00ff00ff00ff00
private def v10 : Nat := 0xffc00000ffc00000
private def v11 : Nat := 0xffc0ffc000000000
private def v12 : Nat := 0xffc0ffc0f8c00000
private def v13 : Nat := 0xffc0ffc0ffc0ffc0
private def v14 : Nat := 0xffff000000000000
private def v15 : Nat := 0xffff0000f8c00000
private def v16 : Nat := 0xffff0000ffff0000
private def v17 : Nat := 0xffffc0c0c0c0c0c0
private def v18 : Nat := 0xffffff00ff00ff00
private def v19 : Nat := 0xffffffc000000000
private def v20 : Nat := 0xffffffc0f8c00000
private def v21 : Nat := 0xffffffc0ffc0ffc0
private def v22 : Nat := 0xffffffc0ffff0000
private def v23 : Nat := 0xffffffc0ffffffc0
private def v24 : Nat := 0xffffffff00000000
private def v25 : Nat := 0xfffffffff8c00000
private def v26 : Nat := 0xfffffffff8c0f8c0
private def v27 : Nat := 0xfffffffff8f80000
def highBanks : Nat → List (List Nat)
  | 0 => [[v20]]
  | 1 => [[v5, v19], [v11, v15], [v12, v14], [v21, v27], [v22, v26], [v23, v25]]
  | 2 => [[v2, v18, v27], [v5, v23, v24], [v6, v16, v19], [v6, v22, v24], [v7, v13, v19], [v7, v21, v24], [v8, v10, v19], [v9, v17, v27], [v11, v16, v26], [v12, v16, v24], [v13, v14, v27], [v13, v15, v24], [v13, v16, v25]]
  | 3 => [[v0, v4, v10, v19], [v2, v7, v18, v24], [v2, v9, v14, v27], [v3, v4, v18, v27], [v5, v13, v16, v24], [v6, v11, v16, v24], [v6, v16, v23, v24], [v7, v9, v17, v24], [v7, v13, v14, v24], [v7, v13, v23, v24], [v8, v10, v23, v24], [v8, v13, v16, v19], [v8, v13, v22, v24], [v8, v16, v21, v24], [v13, v16, v24, v26], [v13, v16, v24, v27]]
  | 4 => [[v0, v4, v10, v23, v24], [v0, v4, v13, v16, v19], [v0, v4, v13, v22, v24], [v0, v4, v16, v21, v24], [v1, v3, v4, v10, v19], [v2, v7, v9, v14, v24], [v2, v8, v16, v18, v24], [v2, v9, v16, v24, v27], [v3, v4, v7, v18, v24], [v3, v4, v9, v14, v27], [v6, v13, v16, v24], [v7, v13, v16, v24], [v8, v9, v16, v17, v24], [v8, v10, v13, v16, v24], [v8, v11, v13, v16, v24], [v8, v13, v14, v16, v24], [v8, v13, v16, v23, v24]]
  | 5 => [[v0, v2, v4, v16, v18, v24], [v0, v4, v9, v16, v17, v24], [v0, v4, v10, v13, v16, v24], [v0, v4, v11, v13, v16, v24], [v0, v4, v13, v14, v16, v24], [v0, v4, v13, v16, v23, v24], [v1, v3, v4, v10, v23, v24], [v1, v3, v4, v13, v16, v19], [v1, v3, v4, v13, v22, v24], [v1, v3, v4, v16, v21, v24], [v2, v7, v9, v16, v24], [v2, v8, v9, v14, v16, v24], [v3, v4, v7, v9, v14, v24], [v3, v4, v8, v16, v18, v24], [v3, v4, v9, v16, v24, v27], [v8, v13, v16, v24]]
  | 6 => [[v0, v2, v4, v9, v14, v16, v24], [v0, v3, v4, v16, v18, v24], [v0, v4, v13, v16, v24], [v1, v2, v3, v4, v16, v18, v24], [v1, v3, v4, v9, v16, v17, v24], [v1, v3, v4, v10, v13, v16, v24], [v1, v3, v4, v11, v13, v16, v24], [v1, v3, v4, v13, v14, v16, v24], [v1, v3, v4, v13, v16, v23, v24], [v2, v8, v9, v16, v24], [v3, v4, v7, v9, v16, v24], [v3, v4, v8, v9, v14, v16, v24]]
  | 7 => [[v0, v2, v4, v9, v16, v24], [v0, v3, v4, v9, v14, v16, v24], [v1, v2, v3, v4, v9, v14, v16, v24], [v1, v3, v4, v13, v16, v24], [v1, v3, v4, v16, v18, v24], [v3, v4, v8, v9, v16, v24]]
  | 8 => [[v0, v3, v4, v9, v16, v24], [v1, v2, v3, v4, v9, v16, v24], [v1, v3, v4, v9, v14, v16, v24]]
  | 9 => [[v1, v3, v4, v9, v16, v24]]
  | _ => []
def highPairs : List (Nat × Nat) := [(6,22), (6,38), (7,23), (7,39), (8,40), (9,41), (10,42), (11,27), (11,43), (12,28), (12,44), (13,29), (13,45), (14,30), (14,46), (15,31), (15,47), (16,48), (17,49), (18,22), (18,50), (19,23), (19,27), (19,51), (20,22), (20,28), (20,52), (21,23), (21,29), (21,53), (24,28), (24,56), (25,27), (25,29), (25,57), (26,27), (26,30), (26,58), (32,40), (32,48), (33,41), (33,49), (34,38), (34,42), (34,50), (35,39), (35,43), (35,51), (36,38), (36,44), (36,52), (37,39), (37,45), (37,53), (25,41), (26,28), (36,40), (15,39), (35,41), (15,27), (20,48), (15,29), (15,23), (19,49)]
theorem highPairsOK : highPairs.all hPairOK = true := by decide +kernel
end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

def highSeed : Nat := 135

def highWords : Array Nat := #[0x70707070707070700ff00ff00ff00ff003f003f003f003f0000ffffffffffff0000ffff0000ffff000000ff00ff00ff00000000ffffffff00000000aaaaaaaa, 0x88000000880000008080808080808080777777777777777755555555555555553f3f3f3f3f3f3f3f33333333333333330f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a, 0x88888888000000008888888088888880888888008800880088880000888800008888000000000000888088808880888088800000888000008800880088008800, 0xaa000000aa000000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00088cc88cc88cc88cc8888888888888888, 0xaaaaaa00aaaaaa00aaaaaa00aa00aa00aaaa0000aaaa0000aaaa000000000000aa80aa80aa80aa80aa800000aa800000aa00aa00aa00aa00aa00aa0000000000, 0xbbbbbbbbbbbbbbbbaaffaaffaaffaaffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaa88888888aaaaaaaa00000000aaaaaa80aaaaaa80, 0xc8c8c0c0c8c8c0c0c8c80000c8c80000c8c0c8c0c8c0c8c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c0c0000000000000c000c000c000c000, 0xccc8ccc8c8c8c8c8ccc0ccc0ccc0ccc0ccc00000ccc00000cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c80000, 0xccccccccc8c80000cccccccc88888888cccccccc00000000ccccccc0ccccccc0cccccc00cc00cc00ccccc8c8c8c8c8c8cccc0000cccc0000cccc000000000000, 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeaeaeaeaeaeaeaeaccccccccccccccccccccccccc8c8c8c8, 0xf0f0a0a0f0f0a0a0f0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0f0c00000f0c00000f0a0f0a0f0a0f0a0, 0xf800f800f800f800f8000000f8000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f000f000f0f0c0c0f0f0c0c0, 0xf8f0f8f0f8f0f8f0f8f0f0f0f8f0f0f0f8c8f8c8f8c8f8c8f8c0ffc0f8c0ffc0f8c0f8c0f8c0f8c0f8c0c8c0f8c0c8c0f8a8f8a8f8a8f8a8f888f888f888f888, 0xf8f8f8f800000000f8f8f8c0f8f8f8c0f8f8f0f0f8f8f0f0f8f8c8c8f8f8c8c8f8f8c0c0f8f8c0c0f8f8a8a8f8f8a8a8f8f88888f8f88888f8f80000f8f80000, 0xfafafafafafafafafafafafaf8f8f8f8fafafafaaaaaaaaafafaaaaafafaaaaafaf0faf0faf0faf0faf0faf0f8f0f8f0f8fff8fff8fff8fff8f8f8f8f8f8f8f8, 0xff000000ff000000ff00000000000000fcfcfcfcfcfcfcfcfcfcfcfcf8f8f8f8fcf0fcf0f8f0f8f0fcccfcccfcccfcccfafffafffafffafffafafffffafaffff, 0xff00ff00f800f800ff00ff00f8000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00bb00bb00ff00ff00aa00aa00ff00ff0088008800ff00ff0000000000, 0xffc0ffc0f8c0f0c0ffc0ffc0f0c0f0c0ffc0ffc000000000ffaaffaaffaaffaaffa0ffa0ffa0ffa0ff88ff88ff88ff88ff00ff00ff00ff00ff00ff00fa00fa00, 0xffccffccccccccccffccccccffccccccffc8ffc8ffc8ffc8ffc8ffc888888888ffc0ffc0ffc0ffc0ffc0ffc0fcc0fcc0ffc0ffc0fac0fac0ffc0ffc0f8c0f8c0, 0xfff0fff0fff0fff0fff0fff0faf0faf0fff0fff0f8f0f8f0fff0fff0f0f0f0f0ffeeffeeffeeffeeffeaffeaffeaffeaffeaffeaaaaaaaaaffccffccffccffcc, 0xffff0000f0f00000ffff0000aaaa0000ffff000088880000ffff000000000000fffcfffcfffcfffcfffafffafffafffafff8fff8fff8fff8fff8fff8f8f8f8f8, 0xffffaaaaffffaaaaffffaaaaaaaaaaaaffff8888ffff8888ffff888888888888ffff0000ffff0000ffff0000ff000000ffff0000fafa0000ffff0000f8f80000, 0xfffff0f0fffff0f0fffff0f0f0f0f0f0ffffeeeeffffeeeeffffeaeaeaeaeaeaffffccccffffccccffffccccccccccccffffc8c8c8c8c8c8ffffc0c0ffffc0c0, 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffff8f8fffff8f8fffff8f8f8f8f8f8, 0xffffffff88000000ffffffff00000000fffffff0fffffff0fffffff0fff0fff0ffffffccffffffccffffffccffccffccffffffaaffffffaaffffffaaffaaffaa, 0xffffffffc0c0c0c0ffffffffbbbbbbbbffffffffaaffaaffffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffff88888888ffffffff88880000, 0xfffffffffafaaaaafffffffffaf0faf0fffffffff8f8f8f8fffffffff8f88888fffffffff8f0f8f0fffffffff0f0f0f0fffffffff0f00000ffffffffcccccccc, 0xffffffffffc0ffc0ffffffffff00ff00fffffffffcfcfcfcfffffffffbfbfbfbfffffffffafffafffffffffffafafffffffffffffafafafafffffffffafaf0f0, 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc]

def highDeadCount : Nat → Nat
  | 2 => 8
  | 3 => 37
  | 4 => 100
  | 5 => 163
  | 6 => 250
  | 7 => 348
  | 8 => 44
  | _ => 0

def highHashes : Nat → Array Nat
  | 2 => #[0xb1248acd89ba6ea464d74832373408b6]
  | 3 => #[0x2e8b2bb12a1a26721fce0fdb0be50991, 0x6cf766105c9c5c97599954e736bd3298, 0xa2919c659b0e92818c768b477f0f70e3, 0xd511ce31c669c4bbc1b3b643a52ca4e2, 0xf3c2f0a1efc6efa0ee46]
  | 4 => #[0x10bb0fe30dc50939085b072e04590266, 0x290b23052284215c200e1e751c8b1811, 0x3cff3c4b3acd3844352933ec31e52a64, 0x57a556ef50ae4ebf4cb64a9b488a451a, 0x752373a170786beb674861405ddf57d0, 0x85cb84e68479833e802c7e617a4e77bb, 0xa1d6973a95e7951d94a38fff8a9c8a24, 0xaeabacf1abdaaa5aaa2ea604a52ca45e, 0xc1acbfd2bdc4bc38ba5eb731b321afd6, 0xced8cd53cc4bcc30c6bbc63dc260c20d, 0xdb56db4cda01d7a0d55fd4e9d350d110, 0xeb62e918e85fe838e737dfe8dedfde1e, 0xfef0fe11f772f0b7]
  | 5 => #[0x939071f060005ab05a202bc012f00be, 0x1274124a110e0cc20b320a9f09ef09ca, 0x22a01e481985189d1637156513e413bd, 0x2e192db82d712d492693244223ab2300, 0x3bd7385235fa355f342d336631372fe4, 0x44a3435a4200418440843fb13f523f36, 0x4db04dac4b0648cc47a8477246a94616, 0x5a2a59b7582c5637532b511c50345001, 0x633e61405ea55e2d5dea5dca5d655c84, 0x71d56b616abf6a3b69f769e569716696, 0x7b3e7841769a759074bd73e1734572bc, 0x856b845780247fe87e377de17d997bc4, 0x9854976a952e939891768f6f8d0988c2, 0xa721a327a2379b9f9b699a3299519933, 0xb497b2fab297b27caccbabb8ab9aa789, 0xbb04ba5eb99bb98cb904b869b6a3b5f0, 0xc74ac5c2c190bfb5be47bd61bc1fbbc9, 0xddeddcefdc3ad86ed416d168cc1ec936, 0xeb27eacfe9d1e838e80be669e510de59, 0xfca7faf0f748f6d2f12eef6beec2edeb, 0xfefffeb0fcb7]
  | 6 => #[0xea10d470d3a0be90a3209fc093403bc, 0x19de1949184c163e1418132a0fd30ef4, 0x252323e122a522a020c91ef91de81aee, 0x28e528b0282b27752688265b25f925e0, 0x3157304e30402f322e0e2de92a8e2a09, 0x39db38a336fa34f834ce33e633243213, 0x44834474406b3f783ed33c233b2f3a72, 0x4da94b4d4b1d4ae34954494447ba4544, 0x574e520851e451b750b750534f3d4e1b, 0x5c2e5c245c065baa5b9c596a577d5775, 0x6773670f63355e815e2d5d8d5cc25c37, 0x6fe26f096be96ba26b1869886850677f, 0x71ec7149713b70da70ce70c070ab70a0, 0x7c6575d174c8743c72b772ab726d7204, 0x81d6810d80827ff87efb7ea97ea67e21, 0x89a7899e87c3856b848382e382c78251, 0x9616953392ab927b924191f98e978d09, 0x9c979b3e9b3d9b1a9b029a9d984e9785, 0xa356a236a17ba1059e5d9dc99ced9c9a, 0xac5cabdeaaeda6aca4d1a444a41fa3f4, 0xb63bb24ab0e2b0c0afdfae8cae50ac69, 0xbcc3bbfab944b8d5b8bbb7f2b704b64d, 0xc3dfc397c2e1c221c1a7c05ebebdbd71, 0xcac2c888c7b1c737c6a4c68bc5dbc53e, 0xd2fed1a2d168d0d9d0d0d00acf50ceb2, 0xdda6dd43db8ddafbd8a9d692d5c9d55f, 0xe756e6abe34ee298e1cfe197dfe8df1a, 0xeef3ecfbec54ea8be976e8ffe8ade81b, 0xf43cf164f137f12af05cf032ef6beef4, 0xfba4f8dff872f77bf5abf4daf457f448, 0xfe95fe48fe03fd89fd7afccffc2cfbfa, 0xff8cff23]
  | 7 => #[0xb510a4409d009ca093b077005580017, 0xe2c0e1c0df80dee0de00dcb0dba0cad, 0x157e15671425127511d3105710340f63, 0x19cb187f17fe17be17b016cc16b4169f, 0x21fc20bc209220841e521dbe1d6d1bf5, 0x27f124c924a3248b2442239323782359, 0x2da72d2b2cb42c8d2c672c292bb92af7, 0x3047300e2ed42ecd2e692e612e5b2e36, 0x3c5f3b813ab7375e3588357f320a30a3, 0x42d241b2414341293f973f723d8f3d2a, 0x479b463a453144b14491435f434e42ec, 0x4e774dac4d554cce4aa14a174a1548cc, 0x5330530552b250b8502f4fa54f124f0f, 0x597b595158ab582c57525612557454d9, 0x5cac5bb95bb05a805a105a0759dd59b7, 0x617f60a960265f145f005df45db05d12, 0x6a1069f76971687d67f2646862b1626e, 0x6df66d786caf6c096c066bf36b066a2a, 0x71ae71657151713f70e670c66f566e18, 0x74c7739572f972ab723771e471c871c4, 0x795278be78a077f677d9771575b5756d, 0x7f287ef57e6e7cc57c177b927ad179d2, 0x86b6866a83b5834182f782ee829e8002, 0x8c1e8b648ac68a958a8c89da89a787c9, 0x9448943893ed939a91768f6f8e5f8e49, 0x9ab399ba995797d797d3975395f19533, 0x9feb9f7c9f669f629e9d9dab9c059b8b, 0xa36aa2caa28ea23da20fa171a0e39ffc, 0xa84ea836a79aa67fa5aca587a418a3f0, 0xad4bad4aad48ac3eab9eab07a8bfa850, 0xb27cb169b065afb0af98af83aeb2addc, 0xb648b627b61fb61cb60db4eeb456b3db, 0xb976b975b968b8cdb849b840b736b696, 0xbfadbe96bd39bd2fbb1fba3dba15b9a5, 0xc4cdc3f3c234c1b2c11dc115c114c0db, 0xce6cccabcbfcc93fc8cac814c60dc601, 0xd3e4d374d213d1e1d01dcf5dcef4ceeb, 0xde22dd8edcdedcb2dafed8f1d897d54e, 0xe430e3d2e346e2c8e24fe01ddfeadfdc, 0xebf9e9f0e7d5e6c8e693e508e4efe4ea, 0xf0eaefd5efccef67eec2edc3edbeec1d, 0xf906f734f69df4a8f31df2fff281f1a9, 0xfca7fc0cfba6fb95fb8ffb55fa63f90a, 0xfefffed8fd7cfd3e]
  | 8 => #[0x148c0cef0c4f0970090108e70730033f, 0x39a232c426be21ce21c51aee16d016cd, 0x60b95e2d5c0650184e744e6f44833ed3, 0x813481267ef4776e7756774174c76ece, 0xd1f3d168c353c221c0c8962a8d09856b, 0xf4daf43ce86bd569]
  | _ => #[]

def highHints : Nat → Nat
  | 2 => 0x10000000000000000000000000200000000010000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000800000004000000000000000000000000000000004000000000000
  | 3 => 0x200800404400020001000000000000000000000080000000000000c000000000000000000020000000010208020004020000000048000200000401000000000000000000000008000002020000000000000000000000001000000200000080008c00000000080000021080000000400020000000000000000000000000
  | 4 => 0x80001908044500000800002300000000000400040041110044824002000000200001800081002000880008001800001000200053440040002000401040022012000000a080400830000010000000000000000000900800010200120825010800800202400000000008c0400800000c0003000000ca0008100101100000024000
  | 5 => 0x11200800210212209008500020000048e4204040520404408828000005184010000000480049001022984c80000101002004200058008842400024000010481ac2200220404018118040a011030004209228002020102c8c0001001421000008000000018046080008820800010000042000094000605103010c0400802
  | 6 => 0x5140346c00800081402041410803020a92808000041600060a48418250082144e18600a0008008420841a7321a4590208042000280325024844200208484318120013114842820000800ac4408023000c420d10809002984c98040800002220890020248623c30d08812a090480010c00140a20509951111084581889000440
  | 7 => 0x526f2c101aac1200422120604dac880a111584dce26e404200510100a03480e1c2b058000116354400de0802e068500390a0560a8804831024d0148491ada48211d34013340d0d1844a55aa00000c180d97223a001a64d08ca0a8e00203405400002c4484a0076e0d116bb8900862810a00001a080c143854151926061905264
  | 8 => 0x400000480002800100000000000000104000000960104000000000000000001080000000000000002402000000000008000000004020000000040000000000010b000000000000100040000002020000808004000180020000000000100800000800000080001000000001000040
  | _ => 0

def highRows : Nat → Array Nat
  | 2 => #[0xc7aa930000000000c7ac650000000000d2a6940000000000c9a8940000000000c7ac910000000000c7ac900000000000c7bf640000000000c7a994]
  | 3 => #[0xc7ac8f1100000000c7ac946b00000000c7aca19400000000c7ac946600000000c7ac946200000000c7ac825400000000c7ac927e00000000e0ac8e71, 0xc7ac946400000000c7ac937800000000c7ac946a00000000c7ac8c6600000000c7ac946f00000000c7ac946900000000c7ac873500000000c7ac9472, 0xc7ac946000000000c7ac863600000000c7ac947700000000c7ac8a6400000000c7ac947100000000c7ac883500000000c7ac947d00000000c7bf5411, 0xc7c0ac6400000000c7ac816400000000c7ac946d00000000c7a98a3500000000c7ac946100000000c7a8941500000000d6c7ac9400000000c7ac8a63, 0xc7ac946800000000d4c7ac9400000000c7b9ac9400000000c7ac9e9900000000c7ac946e]
  | 4 => #[0xc7ac8a6c35000000c7ac948a69000000e0c7ac9471000000c7ac945e15000000c7a98a5e4a000000c7ac8a665e000000c7ac945e11000000c7ac8a5e39, 0xc7947104000000c7ac8a5f35000000c7ac945e12000000c7ac8a513a000000c7ac947106000000c7ac8a5e40000000c7aa8a5e4a000000c7ac945e19, 0xc7ac8a541f000000c7ac845e4a000000c7ac947170000000c7ac8a684a000000c7ac947108000000c7ac998a68000000c7aca09971000000e3c7ac9471, 0xc8ac8a5e4a000000c7ac8a544700000000ac947102000000c7ac8a5e49000000c7ac8a683f000000d6c7aca099000000c7ac8a7135000000c7ac8a5e36, 0xc7ac947104000000c7b78a694a000000c7ac945e17000000c7ac8a7b74000000c7ac8a5e1a000000d6c7ac8a35000000c7ac8a5e48000000c7baac9471, 0xc7ac945015000000c7ac8a5319000000c7beac5e3a000000c7b7ac9419000000c7ac85542d000000c7ac94712d000000c7ac875e4a000000c7ac8a543a, 0xc7ac947102000000c7ac9d9419000000c7ac8a593a000000e0ac8e5e19000000c7ac945019000000c7ac863f2d00000000c7ac7106000000c7ac8a5e43, 0xc7ac947169000000c7ac945b19000000c7b9ac8a35000000c7ac8a6e35000000c7ac8a583a000000c7ac8a541000000000d6c7ac94000000c7ac9f864a, 0xc7ac8a5036000000d5c7ac8a35000000c7ac8a5e38000000c7ac95945e000000c7ac945419000000c7adac945e000000c7a78a5d4a000000c7ac8a6835, 0xc7ac885e4a000000c7b2ac8a5e000000c7b18a6935000000c7ac8a5411000000c7ac947164000000c7ac8a674a000000c7c08a6935000000c7ac947e78, 0xc7ac9408000000c7ac8a683a000000c7ac83544a000000c7ac945219000000c7ac8a5e3a000000c7ac895e4a000000c7ac944e19000000c7ac8a5415, 0xc7ac946935000000c7bf995e11000000c7ac8a7c4a000000c7ac945e13000000c7ac8a5738000000c7ac8a5419000000c7ac8a5519000000c7ac945e10, 0xd6c7ac9471000000d6c7ac8a3f000000c7ac8a734a000000c7aca29471]
  | 5 => #[0xc7ac945e150000d0c7ac8a71350000c7c08a695e4a0000c7ac945e452d0000c7ac945e190f0000ddc7ac8a5e4a0000dbc7ac8a5e4a0000c7ac945e1904, 0xc7ac945e19130000c7ac96945e19000000c7ac8a710c000000ac8a713502000000cac7ac945e000000c7ac94190a0000d6c7aca08a4a0000c7ac8a5e4a20, 0xc7ac8a5e4a100000c7ac998a5e100000c7ac978a5e100000d3c7ac8a3515000000c7ac5e19060000c7ac8a5e4a2f0000c7baac8a71350000d3c7ac8a3511, 0xc7ac8a5e4a300000c7ac8a7135070000c7ac945e19020000c7ac8a8071350000d3c7ac945e190000c7ac8a5e4a2d0000c7ac8a5e4a2b000000c7ac947135, 0xc7ac8a5e4a010000c7aca0945e190000c7ac8a7a5e4a0000cac7ac945e190000c7b3ac945e2d0000c7ac945e19150000c7ac8a7135040000c7ac8a694a35, 0xc7ac8a5e4c4a0000c7ac945e4a230000c7ac9a945e4a000000c7ac9457190000cbc7ac8a5e4a0000c7ac978a5e110000c7b7ac8a35190000c7ac8a817135, 0xc7ac8a5e4a280000c7ac8a5e4a150000dfc7ac8a71350000c7ac8a5e4a11000000c7ac94715e000000c7ac948a710000c7ac8a5e4a090000c7c0ac8a7135, 0xc7ac945e0e0000c7b3ac8a5e2d0000c7ac998a5e190000c7ac945e3e2d0000d6c7ac8a352d0000c7ac8a5e4a370000c7ac998a695e0000c7b1ac8a7135, 0xc7ac8a755e4a000000d6c7ac8a35000000c7ac8a60350000cdc7ac8a5e4a0000c7ac8a7135020000c7ac945e19180000e3c7be5e4a190000c7ac8a5e4a19, 0xc7ac94715e19000000d3c7ac94190000c7ac8a7169350000dac7b7ac8a4a0000cdac8a5e4a2a0000c7b7ac944a2d0000c7ac8a784a1e0000c7ac8a5f5e4a, 0xc7ac8a744e4a0000c7ac8174504a0000dac7aca0864a0000c7ac945e54190000c7aca58a5e3a0000c7b5ac8a5e4a0000c7adac8a5e35000000c7ac713507, 0xc7ac8a5e4a220000c7ac945e190e0000c7ac99815e110000c7ac98945e2d0000dac7ac9d8a4a0000c7ac9d944a2d0000c7ac8a7135340000e0ac8e5e4a2d, 0xc7c3beac5e19000000c7ac8a35080000c7ac8a7135310000c7ac945b4a2d0000c7b08a5e4a260000c7b7ac8a4a2d0000c7ac8a5e4a260000c7ac8a5e4a2c, 0xc7afac945e4a0000cfc7ac8a5e4a0000c7beac5e4b4a0000dec7ac8a78350000c7aeac945e190000c7ac8a5e35100000e0c7ac945e190000c7ac8a795e4a, 0xc7945e19040000c7ac945e4a290000dcc7ac8a5e4a0000c7ac8d5e4a220000c7aca28a71350000dac7ac8a7e350000c7ac945e19060000c7ac8a71350c, 0xd6c7ac8a7135000000c7ac9454190000c7aca08a694a0000c7ac8a5e4a1f0000c7beac5e4a160000c7ac8a716035000000c7ac9471190000e3c7ac945e19, 0xc7ac8a5e3a2d0000c7ac945e190a0000c7b3ac8a715e0000d7c7ac8a5e4a0000c7ac94524a2d0000c7ac8a5e4a2e0000c7ac8a7135330000c7ac8a765e4a, 0xc7ac948a71350000d9c7ac8a5e4a000000ac945e19020000c7b88a695e4a0000c7ac8a5e35190000c7ac8a785e4a0000c7ac8a695e350000dedac7ac8a35, 0xcec7ac8a5e4a0000d8c7ac8a5e4a0000c7ac8a573511000000c7ac945e130000c7b8ac945e190000e3c7ac8a7135000000c78a7135040000ccc7ac8a5e4a, 0xc7ac945e57190000c7ac945e5c190000c7b7ac8a714a0000c7ac8a7170350000c7ac8a7135080000c7b9ac8a5e4a0000c7ac8a5e4d190000c7ac8a6e5e4a, 0xdac7ac8a5e4a0000cac7beac5e4a0000c7beac5e4a15]
  | 6 => #[0xc7c1beac5e4a2d0000cdc7beac5e4a00d3c7ac945e4a2d00c7ac8a5e50351900c7ac8a5e4a41190000c7ac945e2d1900c7ac8a5e3534190000c7ac8a715e35, 0xc7ac8a5e35191800c7ac99945e4a2d00d3c7ac8a5e4a200000c7ac8a5e350e00c7ac945e4a2d020000c7ac945e3f2d00c7beac5e4a2d0d00c7ac8b8a5e3519, 0xe3c7be5e4a2d00c7beb0ac5e4a2d00c7ac8a715e4a350000c7ac8a5e4a1000c7ac8a5e35311900c7aca0945e4a2d0000c7beac5e4a0d00c7ac8a815e4a2d, 0xc7ac945e4a2d190000c78a715e4a040000c7ac94574a2d0000d3c7ac8a351900c7beac5e4a2d1e0000c7beac5e2d0b00c7b7ac8a4a352d00c7adac8a5e4a19, 0xc7b3aca58a5e1900c7beac5e4a2d2a00c7beac5e4a462d0000c7ac8a715e3a00c7beac5e4a2d2600c7ac8a715e351900cdc7ac945e4a2d00e3c7ac8a715e4a, 0xc7ac8a715e4a0a0000cdc7ac945e4a0000c7ac945e4a1900c7ac8a5e564a1900c7ac8a715e4a0800c7ac8a5e4a322d00c7ac8a5e35190c00c7ac945e4a3f2d, 0xc7aca08a5e4a2d0000c7ac998a5e1100c7ac8a5e35190e00c7ac8a815e4a1100c7ac998a5e4a2d0000c7beac5e4a2600c7ac945e4a2d0d00c7ac8a71705e4a, 0xe3c7a58a5e4a190000cac7ac998a5e0000c7ac8a5e473500c7bebdac5e4a2d0000c7ac998a5e150000c7ac945e4a0d00c7ac8a5e35331900c7beac5e4a2d0b, 0xd3c7ac8a5e4a110000d3c7ac944a2d00c7ac945e4a2d1e0000c7ac945e2d0b0000c7ac8a5035190000ac8a715e4a0200c7b0ac945e4a2d00c7ac8a715e4a3a, 0xd3c7ac8a5e4a1500c7b8ac8a715e4a00c7ac8a5e504a2d00c7ac945e4a2d2a00c7ac945e4a462d00c7ac945e4a2d2600c7aeac8a5e351900c7baac8a715e4a, 0xc7ac8a714a3500c7b7aca58a4a1900c7afac8a5e4a350000c7ac5e4a2d030000cdc7ac8a5e4a00c7ac945e4a2d2400c7b4ac8a715e4a00c7ac945e544a2d, 0xc7be5e4a2d0400c7ac8a715e5c4a0000c7ac8a5e3a350000c7ac945e4a2400d1c7ac8a715e4a00c7ac948a5e351900c7ac8a7f5e4a190000c7ac945e4a26, 0xc7c5beac5e4a2d00c7ac8a715e4a0700e3c7beac5e4a2d00c7ac8a80715e4a00c7ac8a5e4a191400c7ac8a715e574a0000c78a5e35190400c7ac945e4a2d0b, 0xc7ac8a7e715e4a00c7ac8a5e4a190500c7ac8a715e4a0400c7beac5e4a2d270000c7ac8a71351900c7beaca55e4a2d00c7beac785e4a2d00e3c7ac8a5e3519, 0xc7ac8a5e35190a00c7beac5e4a2d0a0000c7beac785e4a00e0c7ac945e4a2d00c7c3beac5e4a2d0000c7ac8a714a0a00c7ac8a715e4a3d0000c7ac8a7e7835, 0xc7c0ac8a715e4a00c7ac8a715e4a420000c7ac998a715e0000c7ac8a5e4a2200c7beac5e4d4a2d00c7b7ac8a5e4a1900c7ac8a81715e4a0000c7beac5e4a27, 0xc7ac8a5e3a351900c7ac945e4a352d00d0c7ac8a5e351900c7aca58a5e4b4a00c7ac945e4a2d060000c7b3ac8a5e1900dfc7ac8a715e4a0000c7ac8a5e4a26, 0xe3c7ac945e4a2d0000c7945e4a2d040000c7ac8a5e352b0000c7ac8a5e541900c7adaca58a5e4a00d3c7ac8a715e4a0000ac8a5e3519020000beac5e4a2d02, 0xc7beb8ac5e4a2d0000c7ac8a605e4a00c7ac8a715e4a020000c7ac94544a2d00dac7aca58a5e4a00c7ac94785e4a2d00e3dac7ac8a5e4a0000c7ac8a5e190c, 0xc7aca08a715e4a0000c7ac94785e4a00c7beaca55e4a1900c7ac998a715e4a0000d6c7ac8a5e4a00d1c7ac8a57352d00c7b8ac8a5e351900c7beb4ac5e4a2d, 0xc7beac5e5c4a2d00d1c7beac5e4a2d00c7b3ac8a5e4a1900c7beacab5e4a2d00c7ac945e4d4a2d0000c7ac945e351900c7ac8a71695e4a00c7ac945e4a2d0a, 0xc7ac8a5e35190400c7beac5e4a2d0400c7ac8a5e35190700c7ac8a805e351900c7ac8a5e57351900c7beac5e574a2d00c7ac8a5e5c35190000c7ac715e4a07, 0xc7ac8a715e504a00c7beac7e5e4a2d0000ac945e4a2d0200e3c7ac8a5e4a2d00c7ac8a5e35190f0000c7ac8a5e35110000d1c7ac945e2d0000c7aca0995e19, 0xc7ac8a815e351900c7beac5e4a2d030000c7b7ac8a4a190000cac7ac8a5e350000c7ac8a35190a00c7beac8a5e4a190000c7beac4a2d0a0000c7ac8a5e3515, 0xc7ac948a5e1900c7c0ac8a5e35190000c7ac8a785e4a00c7c0beac5e4a2d00c7beac5e4a422d0000c7ac947e5e2d00c7b4ac945e4a2d00c7b8ac945e4a2d, 0xd1c7ac945e4a2d0000c7ac945e422d00c7b1ac8a5e35190000c7ac8a5e4a0800c7beac5e5a4a2d00dfc7ac8a5e351900dfc7beac5e4a2d000000c7ac8a5e3a, 0xc7ac945e4a2d0400e3c7ac8a5e4a1100c7ac945e574a2d00d3c7ac8a5e351900d3c7beac5e4a2d00c7ac945e5c4a2d000000c7ac8a54190000c7ac8a715e0b, 0xc7ac947e5e4a2d00c7aca58a5e4a1500c7ac9b945e4a2d00c7ac8a5e35191100c7ac8a5e35190200c7ac8a715e4a4600c7beac5e4a2d0200c7aca58a5e4a11, 0xc7b8ac8a5e4a2d00cac7ac8a5e35190000c7ac944a2d0a0000c7aca08a714a00c7aca28a715e4a00c7b3ac8a5e352d00c7ac8a5e35191500cac7aca58a5e4a, 0xc7adac8a5e4a00c7ac815e504a2200c7beac5e4a442d00c7aca5998a5e1900dac7ac8a815e4a00c7b4ac8a5e4a2d00c7aca08a5e35190000c7ac8a5e4a3a, 0xd6c7ac8a715e4a0000c7ac5e35190700c7ac8a715e4a0b0000c7ac8a57351900c7beac5e4a2d190000c7ac5e4a2d0600c7ac945e4a422d00c7ac8a71605e4a, 0xc7ac8a5e3a1900cdc7beac5e4a2d]
  | 7 => #[0xc7b0ac8a5e4a352d00c7ac8a5e4a190a00c7ac8a5e4a3c2d0000c7ac8a5e4a2000c7ac8a785e504ac7ac8a5e4a35312d00c7ac8a5e4a350dc7aca58a5e4a2d0d, 0xc7aca58a5e4a0d00d3c7ac8a4a352dc7ac8a5e4a352d1e00c7ac8a785e4a0dc7ac8a5e4a352d2200c7ac8a5e352d0b00c7ac8a5e4d4a1900c7c4ac8a5e4a2d, 0xc7ac8a5e4a352d2600e3c7a58a5e4a2dc7b0aca58a5e4a2d00c7ac998a5e3d2d00c7ac8a5e4a2d0f00e3aca58a5e4a2d00c7ac998a7e5e2d00cdc7ac8a5e4d4a, 0xc7ac8a5e4a352d0c00c7aca48a5e4a2dc7b3aca58a5e4a2dc7ac8a5e4a352d2ac7ac8a5e4a46352dc7aca58a5e4a2d1ec7aca58a5e4a2d2200c7aca58a5e2d0b, 0xc7b0ac8a785e4a0000ac8a5e4a1902c7aca58a5e4a2d2ac7aca58a5e4a462dc7aca58a5e4a2d2600c7b8ac8a574a2d00c7ac998a5e422d00c7ac8a5e4a3522, 0xc7b6ac8a5e4a2d00c7aca58a5e4a2200c7ac8a785e4a1e00c7ac8a785e4a220000c7ac8a5e4a2d00c7ac8a5e4a3526c7ac998a5e574a2d00e3c7ac8a5e4a22, 0xc7beaca58a5e4a2d00c7b4ac8a5e4a19c7ac8a5e4a352d0b00c7b8ac8a5e4a1900c7aca58a5e4a2600c7ac8a785e4a2600c7b1ac8a5e4a2d00e3c7ac8a5e4a26, 0xd3c7ac8a5e4a422d00c7ac8a7f5e4a2d00cdc7b4ac8a5e4a00c7b7aca58a4a2d00c7ac8a785e4a2ac7ac8a5e4a35332d00c7ac8a785e4a4600cdc7b8ac8a5e4a, 0xc7c0ac998a5e4a2d00d1c7ac8a5e4a1900c7ac8a5e4a2d1100c7ac8a504a352dc7aca58a5e4a2d0bc7ac998a815e4a2d00dec7ac8a5e4a2d00c7ac8a5c574a2d, 0xcdc7ac8a5e574a00c7ac8a5e4a190700c7ac8a805e4a1900c7ac8a5e574a1900c7ac8a5e4a2d1500c7ac8a5e5c4a1900c7ac8a5e4a2d0500d1cdc7ac8a5e4a, 0xd3c7b8ac8a4a2d00cdc7ac8d8a5e4a00c7ac8a5e4a190400c7ac81805e4a2d00c7ac8d8a5e4a1900c7ac8a785e4a0bc7aca58a5e4a2d2500cdc7ac8a805e4a, 0xcdc7ac8a7e5e4a0000c7ac8a5e4a15d3c7ac998a5e4a2d00c7ac8a7e5e4a1900c7b7ac8a5e4a2d00c7ac998a5e2d1900c7ac8a5e4a190f0000c7ac8a5e4a11, 0xc7ac8a815e4a19d3c7aca08a5e4a2dc7ac8a815e504a2d00cdc7ac8a5e4a3dc7ac948a5e4a352d0000cac7ac8a5e4a0000c7ac8a4a190a00c7ac8a5e4a3d19, 0xc7ac8a5e4a2d1b00c7ac8a5e4a342de3c7ac8a5e4a352d0000c7ac998a5e1900c78a5e4a352d0400c7b4ac8a5e4a2200c7b8ac8a5e4a2200cdc7ac8a815e4a, 0xc7aca38a5e4a2d00cdc7c0ac8a5e4a00cdc7ac8a5e4a4200d3c7ac8a5c4a2d00c7c0ac8a5e4a1900c7ac8a5e4a4219c7ac8a785e4a352d0000c7b3ac8a5e2d, 0xe3c7aca58a5e4a2d00dfcdc7ac8a5e4a00c7a58a5e4a2d04c7aca0998a5e4a2d00dfc7ac8a5e4a19c7afaca58a5e4a2d00c7b4ac8a5e4a2600c7b8ac8a5e4a26, 0xc7ac8a5e574a220000cdac8a5e4a2a0000c7ac8a784a1ec7ac8a5e4a352d0a00c7ac8a785e4a3500d1c7ac8a5e4a22c7aca58a785e4a2d00dfc7ac815e4a2d, 0xc7aca08a574a2d00c7ac8d8a5e4a2200d3cdc7ac8a5e4a00c7afaca58a5e4a00d1c7ac8a5e4a26c7ac8a5e4d4a352d00d3c7ac8a5e4a1900c7ac8a805e4a22, 0xc7ac8a5e574a2600e5c7ac8a5e4a2dc7aca58a5e4a2d0ac7aca58a5e4a412d00c7ac8a5e4a312d00c7aca58a785e4a00e3c7ac8a785e4a00c7ac8a5e4a2204, 0xc7aca58a5e4d4a2d00e3c7c08a5e4a2d00c7ac8a5e4a191100c7beaca55e4a2d00c7ac8a5e4a260700c7ac8a5e4a190200c7ac8a805e4a2600e6c7ac8a5e4a2d, 0xd0c7ac8a5e4a352d00cdc7ac998a5e4a00c7b3ac8a5e4a2d00c7ac8a5e4a3d2200c7ac8a5e4a191500c7ac998a5e4a1900c7ac8a7e5e4a2200c7ac8a5e4a2d21, 0xc7ac8a785e4a0a00ac8a5e4a352d0200cdc7aca08a5e4a00c7aca08a5e4a1900c7ac8a815e4a22c7ac8a5e4b4a352d00d1c7ac8a5e352d00cac7ac8a5e4a19, 0xc7ac5e4a190700e2c7ac8a5e4a2d00c7ac8a815e4a2600c7ac8a5e4a2d0c00c7c0ac8a5e4a2200c7ac8a5e4a422200c7ac8a785e4d4a00c7bcac8a5e4a2d, 0xc7ac8a7e5e352dc7b4ac8a5e4a352dc7b8ac8a5e4a352d00c7c0ac8a5e4a2600c7ac8a5e4a422600c7ac8a5e4a2d1c00c7ac8a5e4b4a3500aca58a5e4a2d02, 0xc7ac8a5e504a19c7b4aca58a5e4a2d00d3c7ac8a5e4a22c7b8aca58a5e4a2d0000c7b08a5e4a260000c7b7ac8a4a2d00c7ac8a5e3d352d00c7beac8a5e4a2d, 0xc7ac8a5e4e4a2dd1c7ac8a5e4a352d00c7ac8a5e42352d00c7ac8a5e4a332d00d3c7aca08a4a2d00c7ac8b8a5e4a1900cdc7ac8a5e504a00c7ac945e4a352d, 0xc7ac8a5e4a352d07c7ac8a805e4a352d00c7c6ac8a5e4a2dc7ac8a5e574a352d0000c7ac8a5e4a0ec7ac8a5e5c4a352dc7aca58a5e564a2d00d3c7ac8a5e4a26, 0xc7ac8a5e4a352d04c7ac8d8a5e4a352dd1c7aca58a5e4a2d00c7ac8a5e4a191800c7b4ac8a785e4a00c7b8ac8a785e4a00c7bbac8a5e4a2d00c7ac998a5e4a22, 0xc7ac8a5e4a352d0fc7aca58a5e574a2d00c7ac998a5e4a26c7aca58a5e5c4a2d00c7aca08a5e4a2200c7ac8a5e4a2d1d00c7aca0995e4a2d00c7ac8a5e4a2d25, 0xc7ac8a4a352d0a00c7aca08a5e4a26c7ac8a5e4a3d352dc7aca58a5e4a2d04c7aca58d8a5e4a2dc7ac8a7e5e4a352dc7aca58a5e4a2d07c7aca58a805e4a2d, 0xc7ac8d5e4a22c7ac8a815e4a352d00d1c7ac8a785e4a00c7ac8a5e4a1e1900c7ac8a5e4a22190000c7ac8a5e190b00cdc7b0ac8a5e4a00c7c2ac8a5e4a2d, 0xc7ac8a715e4a1900c7ac8a80785e4a00c7aca58a4a2d0ac7aca58a5e4a3d2d00c7ac8a785e574a00d1c7b4ac8a5e2d00c7ac8a785e5c4ac7aca58a7e5e4a2d, 0xc7ac8a5e4a2a1900c7ac8d8a785e4a00c7ac8a5e4a4619e3c7ac8a815e4a2dc7c0ac8a5e4a352dc7ac8a5e4a42352d00c7ac8a5e4a261900c7ac8a785e4a07, 0xe3c7c0ac8a5e4a2d00c7afac8a5e4a2ddfc7ac8a5e4a352d00c7ac8a5e504a2200cdc7ac8a5e4a2ac7aca58a815e4a2d00c7ac8a785e4a0400c7ac948a5e4a2d, 0xc7ac8a5e504a2600c7ac8a785e4a3dc7b1ac8a5e4a352d00c7ac8a7e785e4ac7c0aca58a5e4a2d00c7aca08a504a2dc7aca58a5e4a422d00c7ac8a5e4a3b2d, 0xc7ac8a5e4a190b0000c7afac8a5e4a00e7c7ac8a5e4a2dd3c7ac8a5e4a352d00c7ac8a5e4a190e00c7ac8a81785e4adfc7aca58a5e4a2d00c7ac8a5e352d19, 0xdfc7ac8a785e4a00c7b4ac8a5e422dd3c7aca58a5e4a2d00c7ac8a5e4a412dc7ac8a5e4a352d02c7aca58a7f5e4a2d00c7c0ac8a785e4a00c7ac8a785e4a42, 0xc7aca5998a5e4a2d00c7b0ac8a5e4a26c7aca58a5e4a2d05e3c7ac998a5e4a2dc7aca08a5e4a352dc7aca58a5e4a2d0200c7ac8a5e4a221ec7ac998a5e4a352d, 0xc7ac8a574a352dc7aca5a08a5e4a2d00e1c7ac8a5e4a2d00d0c7ac8a5e4a2d00c7ac8a5e4a462200c7ac8a5e4a262200d3c7ac8a785e4a00c7aeac8a5e4a19, 0xc7ac998a785e4ac7b7aca58a5e4a2dd1c7ac8a5e574a2d00c7ac8a785e4a02cdc7ac8a5e4a352d00c7ac8a5e4b4a2d00c7ac5e4a352d07c7ac8a5e4a352d19, 0xdac7ac8a5e4a2d00c7ac8a7e4a352dc7ac8a5e4a35342dcdc7aca58a5e4a2d0000c7ac8a5e4d1900c7aca55e4a2d07c7aca58a5e4a2d1900c7ac8a5e4f4a2d, 0xc7b3aca58a5e2dc7ac8a5e4a352d0d00c7ac9c8a5e4a2d00cdc7ac8a5e4a350000c7ac8a5e4b4a00c7ac8a5e4a3519c7ac8a5e504a352d00c7aca08a785e4a, 0xc7ac8a5e564a2d00e3cdc7ac8a5e4a00c7ac8a5e4a2d2000c7ac8a785e4a1900e4c7ac8a5e4a2dc7aca58a5e504a2d00e3c7ac8a5e4a190000c78a5e4a1904, 0xdac7ac8a5e4a00d1c7ac998a5e2d00cdc7aca58a5e4a00cdc7ac8a785e4a]
  | 8 => #[0xc7ac8a7e5e4a2d00c7ac8a5e4a2d0400c7ac8d8a5e4a2d00c7ac8a5e4a2d0700c7ac8a805e4a2d00c7ac8a5e574a2d00c7ac8a5e5c4a2d00d1c7ac8a5e4a2d, 0xc7ac8a5e4a2d0200d3c7ac8a5e4a2d00dfc7ac8a5e4a2d00c7c0ac8a5e4a2d00c7ac8a5e4a422d00c7ac8a815e4a2d0000c7ac8a4a2d0a00c7ac8a5e4a3d2d, 0xc7ac8a5e4a2d0d0000cdc7ac8a5e4a00c7ac8a5e504a2d00cdc7ac8a5e4a2d0000c7ac5e4a2d0700c7ac8a5e4a2d1900c7aca08a5e4a2d00c7ac998a5e4a2d, 0xc7ac8a5e4a2d2a00c7ac8a5e4a462d00c7ac8a5e4a2d2600c7ac8a5e4a2d1e00c7ac8a5e4a2d220000c7ac8a5e2d0b00c7b0ac8a5e4a2d0000c7ac8a5e4a0d, 0xc7ac8a5e4a2d0a0000c7ac8a785e4a00c7ac8a785e4a2d00e3c7ac8a5e4a2d0000c78a5e4a2d0400c7ac8a5e4a2d0b0000c7ac8a5e4a260000c7ac8a5e4a22, 0xc7b4ac8a5e4a2d00c7b8ac8a5e4a2d0000ac8a5e4a2d0200c7ac8a5e4d4a2d]
  | _ => #[]

def highHashAt (t i : Nat) : Nat := dataAt (highHashes t) 16 8 i

def highRowAt (t i : Nat) : List Nat :=
  (decFields 8 10 (dataAt (highRows t) 64 8 i)).map
    (fun key => dataAt highWords 64 8 (key-1))

def highRanks : Nat → Nat
  | 2 => 0x80402010080402010080402010080402010080402010070381c0e070381c0e07038140a05028140a050201006030180c0603018080402010080201008040201008040201008000000
  | 3 => 0x25128944a23100804020100803e1f0f078381b0d86c341a0d06830170b0542a140984824120884422100783c1c0e0602c140a05028140a0502812080381408040180c0603010000000
  | 4 => 0x6431188c26030170b65b2c154a4502613094472210c84411f0ec70371b8dc6633190c05a2b150a44e25128904622108843c1d0d86430180b05026110883c1e0b0482010070280c0200
  | 5 => 0xa34fa79389b4c24d229146a31168a44a210c85409e8ee74399c4de6d3699cca6330980bc5d2c958a64f279249046200f478381b0d05e2b1409846210e07034170b050240d0601c0600
  | 6 => 0xfa78bb5cee26eb61acd26732d90c2602f970b257aad4ea44fa75329447a250c82401f8f675379bcd8602f164ac55269288e421f8e86c35190b85625110742e1308834160a028040200
  | 7 => 0x15cab53e9947a04fa6f32964a651238f46a2f1086409f2f576399c2d968b358cc35fae56cb055a953e9245a11047d3b9b0d0632e160a64c23914843e190c05624108782a110400c0200
  | 8 => 0x2c160b0542a150a45229148a45026130984c231188c46231188c46231188c442210884401e0e87432190c06030170a8542a140904822110803c1e0e070381a0b058280e07028080200
  | _ => 0

def highCut := knownDead highSeed highDeadCount highHashAt highRowAt highHints highRanks

def highDeadCase (t i : Nat) : Bool := deadCheck highCut highPairs (highRowAt t i) t

def highDeadBlock (t n i : Nat) : Bool := span (highDeadCase t) n i

end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

def highNegAt (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) (da : Nat × Nat × Nat) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let a := da.1
  slack ≥ 1 &&
    (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
     let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
     let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
     (uok0 || uok1) &&
     (let w := negD dm a
      w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
        let dw := (w, pneg)
        let ra := dws.erase da
        ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))

def highBinAt (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) (da db : Nat × Nat × Nat) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  let a := da.1
  let b := db.1
  a ≤ b &&
    [false, true].any fun conj =>
      let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
      let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
      let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
      let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
      (ok0 || ok1a || ok1b || ok2) &&
      (let w := if conj then andD dm a b else orD dm a b
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, pz)
         let r := (dws.erase da).erase db
         ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

def nextHighAt (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) (da : Nat × Nat × Nat) : Bool :=
  highNegAt dm mp s slack dws f da || (dws.erase da).any (highBinAt dm mp s slack dws f da)

theorem nextHighAt_any (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) :
    dws.any (nextHighAt dm mp s slack dws f) = nextD_cov dm mp s slack dws f := rfl

def deadAt (cut : Nat → List Nat → Bool) (ps : List (Nat × Nat))
    (s : Nat) (w : List Nat) (i : Nat) : Bool :=
  let mp := maskP ps.length
  let dws := w.map (hdecor ps)
  dws[i]?.all fun da =>
    !nextHighAt hdom mp s (s + 2 - w.length) dws (hopenCached cut mp s) da

theorem deadAt_sound {cut : Nat → List Nat → Bool} {ps : List (Nat × Nat)}
    {s : Nat} {ws : List Nat}
    (parts : ∀ i, i < ws.length → deadAt cut ps s ws i = true) :
    deadCheck cut ps ws (s+1) = true := by
  simp only [deadCheck]
  rw [← nextHighAt_any]
  rw [Bool.not_eq_true']
  by_contra bad
  obtain ⟨a, ha, hf⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have h := parts i (by simpa using hi)
  simp only [List.getElem_map] at hf
  simp [deadAt, List.getElem?_eq_getElem hi, hf] at h

def deadPair (cut : Nat → List Nat → Bool) (ps : List (Nat × Nat))
    (s : Nat) (w : List Nat) (i j : Nat) : Bool :=
  let mp := maskP ps.length
  let dws := w.map (hdecor ps)
  let f := hopenCached cut mp s
  let slack := s + 2 - w.length
  dws[i]?.all fun da =>
    match j with
    | 0 => !highNegAt hdom mp s slack dws f da
    | k + 1 => ((dws.erase da)[k]?).all fun db => !highBinAt hdom mp s slack dws f da db

theorem deadPair_sound (cut : Nat → List Nat → Bool) (ps : List (Nat × Nat))
    (s : Nat) (w : List Nat) (i : Nat)
    (parts : ∀ j, j < w.length + 1 → deadPair cut ps s w i j = true) :
    deadAt cut ps s w i = true := by
  cases he : (w.map (hdecor ps))[i]? with
  | none => simp [deadAt, he]
  | some da =>
    simp only [deadAt, he, Option.all_some, nextHighAt, Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · simpa only [deadPair, he, Option.all_some, Bool.not_eq_true'] using parts 0 (by omega)
    · by_contra bad
      obtain ⟨b, hb, ht⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false bad)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have bound : ((w.map (hdecor ps)).erase da).length ≤ w.length :=
        (List.length_erase_le).trans (by simp)
      have hp := parts (j+1) (by omega)
      rw [deadPair, he] at hp
      simp only [Option.all_some, List.getElem?_eq_getElem hj, ht] at hp
      cases hp

end Pivot109931.HighCert

namespace Pivot109931.HighCert

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

section

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem hS (t n i : Nat) (h : highDeadBlock t n i = true) :
    ∀ j, i ≤ j → j < i+n → highDeadCase t j = true := span_ok h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer2 : ∀ i, 0 ≤ i → i < highDeadCount 2 → highDeadCase 2 i = true :=
  (hS 2 8 0 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer3 : ∀ i, 0 ≤ i → i < highDeadCount 3 → highDeadCase 3 i = true :=
  (range_split (hS 3 24 0 (by decide +kernel)) (hS 3 13 24 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer4 : ∀ i, 0 ≤ i → i < highDeadCount 4 → highDeadCase 4 i = true :=
  (range_split (range_split (hS 4 24 0 (by decide +kernel)) (hS 4 24 24 (by decide +kernel))) (range_split (hS 4 24 48 (by decide +kernel)) (range_split (hS 4 24 72 (by decide +kernel)) (hS 4 4 96 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer5 : ∀ i, 0 ≤ i → i < highDeadCount 5 → highDeadCase 5 i = true :=
  (range_split (range_split (hS 5 24 0 (by decide +kernel)) (range_split (hS 5 24 24 (by decide +kernel)) (hS 5 24 48 (by decide +kernel)))) (range_split (range_split (hS 5 24 72 (by decide +kernel)) (hS 5 24 96 (by decide +kernel))) (range_split (hS 5 24 120 (by decide +kernel)) (hS 5 19 144 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer6 : ∀ i, 0 ≤ i → i < highDeadCount 6 → highDeadCase 6 i = true :=
  (range_split (range_split (range_split (hS 6 24 0 (by decide +kernel)) (hS 6 24 24 (by decide +kernel))) (range_split (hS 6 24 48 (by decide +kernel)) (range_split (hS 6 24 72 (by decide +kernel)) (hS 6 24 96 (by decide +kernel))))) (range_split (range_split (hS 6 24 120 (by decide +kernel)) (range_split (hS 6 24 144 (by decide +kernel)) (hS 6 24 168 (by decide +kernel)))) (range_split (hS 6 24 192 (by decide +kernel)) (range_split (hS 6 24 216 (by decide +kernel)) (hS 6 10 240 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer7 : ∀ i, 0 ≤ i → i < highDeadCount 7 → highDeadCase 7 i = true := by
  intro i _ hi
  change i < 348 at hi
  interval_cases i <;>
    (apply deadAt_sound (s := 6)
     intro j hj
     first | change j < 5 at hj | change j < 6 at hj | change j < 7 at hj | change j < 8 at hj
     interval_cases j <;> decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadLayer8 : ∀ i, 0 ≤ i → i < highDeadCount 8 → highDeadCase 8 i = true := by
  intro i _ hi
  change i < 44 at hi
  interval_cases i <;>
    (apply deadAt_sound (s := 7)
     intro j hj
     first | change j < 5 at hj | change j < 6 at hj | change j < 7 at hj | change j < 8 at hj
     interval_cases j <;>
       (apply deadPair_sound
        intro k hk
        first | change k < 6 at hk | change k < 7 at hk | change k < 8 at hk | change k < 9 at hk
        interval_cases k <;> decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highDeadCases (t i : Nat) (hi : i < highDeadCount t) : highDeadCase t i = true := by
  by_cases bound : t ≤ 8
  · interval_cases t <;> first | exact highDeadLayer2 i (Nat.zero_le _) hi | exact highDeadLayer3 i (Nat.zero_le _) hi | exact highDeadLayer4 i (Nat.zero_le _) hi | exact highDeadLayer5 i (Nat.zero_le _) hi | exact highDeadLayer6 i (Nat.zero_le _) hi | exact highDeadLayer7 i (Nat.zero_le _) hi | exact highDeadLayer8 i (Nat.zero_le _) hi | simp [highDeadCount] at hi
  · have ht : highDeadCount t = 0 := by
      rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
        first | rfl | omega
    omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highCutNo (t : Nat) (ws : List Nat) (h : RunD hdom hout t ws) : highCut t ws = false :=
  deadTable_sound highPairsOK highDeadCases h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def highGoodBlock (t : Nat) : Bool := (highBanks (t+1)).all (knownStep highBanks highPairs highCut t)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG0 : highGoodBlock 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG1 : highGoodBlock 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG2 : highGoodBlock 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG3 : highGoodBlock 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG4 : highGoodBlock 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG5 : highGoodBlock 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG6 : highGoodBlock 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG7 : highGoodBlock 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highG8 : highGoodBlock 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem highGoodBlocks (t : Nat) (ht : t ≤ 8) : highGoodBlock t = true := by
  interval_cases t
  · exact highG0
  · exact highG1
  · exact highG2
  · exact highG3
  · exact highG4
  · exact highG5
  · exact highG6
  · exact highG7
  · exact highG8

end

end Pivot109931.HighCert

namespace Pivot109931

theorem bump_kept {α : Type} (b : Bool) (a : α) (xs : List α) :
    (kept b a xs).length = xs.length + b.toNat := by
  cases b <;> simp [kept, Bool.toNat]

theorem runBound {t : Nat} {pending : Bool} {ws : List Word}
    (hrun : MacroRun mask goal t pending ws) :
    ws.length + pending.toNat ≤ t + 1 := by
  induction hrun with
  | done => decide
  | perm hp _ ih => simpa only [hp.length_eq] using ih
  | one save _ _ ih =>
    simp only [List.length_cons, bump_kept] at ih ⊢
    omega
  | two conj ka kb _ _ ih =>
    simp only [List.length_cons, bump_kept] at ih ⊢
    omega
  | pivot kh kk _ _ _ ih =>
    simp only [List.length_cons, bump_kept, Bool.toNat_false, Bool.toNat_true] at ih ⊢
    omega

abbrev State := Nat × Bool × List Word

def isNovel (t : Nat) (pending special : Bool) (stock : List Word) (z : Word) : Bool :=
  z.1 != 0 && z.1 != mask &&
  (special || (z.2 != 0 && z.2 != mask)) &&
  (z.1 != goal.1 || decide (10 ≤ 11 - t - (!pending).toNat)) &&
  (z.2 != goal.2 || decide (9 ≤ 11 - t - 2 * (!pending).toNat)) &&
  stock.all (fun w => z.1 != w.1 && (special || z.2 != w.2))

theorem novelTransfer {t : Nat} {pending special : Bool} {as bs : List Word} {z : Word}
    (hp : as.Perm bs) (hn : Novel mask goal t pending special as z) :
    Novel mask goal t pending special bs z := by
  obtain ⟨h0, hm, hd, hhigh, hlow, hh⟩ := hn
  refine ⟨h0, hm, fun w hw => hd w (hp.mem_iff.mpr hw), ?_, hlow, hh⟩
  intro hs
  obtain ⟨h0, hm, hd⟩ := hhigh hs
  exact ⟨h0, hm, fun w hw => hd w (hp.mem_iff.mpr hw)⟩

theorem isNovel_sound {t : Nat} {pending special : Bool} {stock : List Word} {z : Word}
    (h : Novel mask goal t pending special stock z) :
    isNovel t pending special stock z = true := by
  obtain ⟨h0, hm, hd, hhigh, hlow, hh⟩ := h
  have hlow' : (z.1 != goal.1 || decide (10 ≤ 11 - t - (!pending).toNat)) = true := by
    by_cases e : z.1 = goal.1 <;> simp [e, hlow]
  have hh' : (z.2 != goal.2 || decide (9 ≤ 11 - t - 2 * (!pending).toNat)) = true := by
    by_cases e : z.2 = goal.2 <;> simp [e, hh]
  have hhigh' : (special || (z.2 != 0 && z.2 != mask)) = true := by
    cases special with
    | true => rfl
    | false =>
      obtain ⟨hz, hm, _⟩ := hhigh rfl
      simp [hz, hm]
  have hstock : stock.all (fun w => z.1 != w.1 && (special || z.2 != w.2)) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    cases special with
    | true => simp [hd w hw]
    | false => simp [hd w hw, (hhigh rfl).2.2 w hw]
  simp [isNovel, h0, hm, hhigh', hlow', hh', hstock]

def checkPivot (h k : Word) : Bool :=
  let delta := goal.1 ^^^ goal.2
  h.1 &&& delta == 0 && k.1 &&& delta == delta

theorem checkPivot_sound {h k : Word} (hp : PivotRows goal h k) :
    checkPivot h k = true := by
  simp [checkPivot, hp.1, hp.2]

def acceptLite (s : State) : Bool :=
  let (t, pending, ws) := s
  (ws.length + pending.toNat ≤ t + 1) && (!pending || 2 ≤ t)

theorem waitingFuel {t : Nat} {pending : Bool} {ws : List Word}
    (h : MacroRun mask goal t pending ws) : pending = true → 2 ≤ t := by
  induction h with
  | done => decide
  | perm _ _ ih => exact ih
  | one _ _ _ ih => intro hp; have := ih hp; omega
  | two _ _ _ _ _ ih => intro hp; have := ih hp; omega
  | pivot _ _ _ _ _ _ => intro hp; omega

theorem acceptLite_sound {t : Nat} {pending : Bool} {ws : List Word}
    (h : MacroRun mask goal t pending ws) :
    acceptLite (t, pending, ws) = true := by
  have hflag : (!pending || 2 ≤ t) = true := by
    cases pending
    · rfl
    · simpa using waitingFuel h rfl
  simp [acceptLite, hflag, runBound h]

def flags : List Bool := [false, true]

def advanceLite (allow : State → Bool) (t : Nat) (pending : Bool) (ws : List Word) : List State :=
  let normal := t - 1
  let afterMacro := t - 2
  let newStates :=
    if t = 0 then [] else ws.flatMap fun a =>
      let rest := ws.erase a
      let step (t : Nat) (pending special : Bool) (z : Word) (tails : List (List Word)) :=
        tails.filterMap (fun tail =>
          let s : State := (t, pending, z :: tail)
          if allow s && isNovel t pending special ws z && acceptLite s then some s else none)
      step normal pending false (unary mask a) (flags.map fun ka => kept ka a rest) ++
      rest.flatMap fun b =>
        let rest₂ := rest.erase b
        let tails := flags.flatMap fun ka => flags.map fun kb => kept ka a (kept kb b rest₂)
        (if pending && 2 ≤ t && checkPivot a b
          then step afterMacro false true (mix a b) tails else []) ++
        if a.1 ≤ b.1 then flags.flatMap fun conj =>
          step normal pending false (binary conj a b) tails
        else []
  newStates

theorem erasePerm {a : Word} {r ws : List Word}
    (hp : (a :: r).Perm ws) : r.Perm (ws.erase a) := by
  have hh := hp.erase a
  simpa using hh

theorem take_head {a : Word} {r ws : List Word}
    (hp : (a :: r).Perm ws) : a ∈ ws := hp.mem_iff.mp (by simp)

theorem keptPerm {α : Type} (w : α) (flag : Bool) {xs ys : List α} (hp : xs.Perm ys) :
    (kept flag w xs).Perm (kept flag w ys) := by
  cases flag
  · exact hp
  · exact hp.cons w

theorem keptSwap {α : Type} {a b : α} (ka kb : Bool) (r : List α) :
    (kept ka a (kept kb b r)).Perm (kept kb b (kept ka a r)) := by
  cases ka <;> cases kb <;> simp [kept, List.Perm.swap]

theorem flags_mem (b : Bool) : b ∈ flags := by cases b <;> decide

theorem advanceLite_one {allow : State → Bool} {t : Nat} {pending save : Bool} {a : Word}
    {r ws : List Word} (hp : (a :: r).Perm ws)
    (hn : Novel mask goal t pending false (a :: r) (unary mask a))
    (hg : allow (t, pending, unary mask a :: kept save a (ws.erase a)) = true)
    (ha : acceptLite (t, pending, unary mask a :: kept save a (ws.erase a)) = true) :
    (t, pending, unary mask a :: kept save a (ws.erase a)) ∈ advanceLite allow (t + 1) pending ws := by
  simp only [advanceLite, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  apply List.mem_flatMap.mpr
  refine ⟨a, take_head hp, List.mem_append_left _ ?_⟩
  have hb := isNovel_sound (novelTransfer hp hn)
  simp only [hb]
  apply List.mem_filterMap.mpr
  refine ⟨_, List.mem_map.mpr ⟨save, flags_mem save, rfl⟩, ?_⟩
  simp only [ha, hg, Bool.true_and, ↓reduceIte]

theorem advanceLite_two {allow : State → Bool} {t : Nat} {pending conj ka kb : Bool}
    {a b : Word} {r ws : List Word} (hp : (a :: b :: r).Perm ws) (hab : a.1 ≤ b.1)
    (hn : Novel mask goal t pending false (a :: b :: r) (binary conj a b))
    (hg : allow (t, pending, binary conj a b :: kept ka a (kept kb b ((ws.erase a).erase b))) = true)
    (ha : acceptLite (t, pending, binary conj a b :: kept ka a (kept kb b ((ws.erase a).erase b))) = true) :
    (t, pending, binary conj a b :: kept ka a (kept kb b ((ws.erase a).erase b))) ∈
      advanceLite allow (t + 1) pending ws := by
  simp only [advanceLite, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  apply List.mem_flatMap.mpr
  refine ⟨a, take_head hp, List.mem_append_right _ ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, take_head (erasePerm hp), List.mem_append_right _ ?_⟩
  simp only [hab, ↓reduceIte]
  apply List.mem_flatMap.mpr
  refine ⟨conj, flags_mem conj, ?_⟩
  simp only [isNovel_sound (novelTransfer hp hn), ↓reduceIte]
  apply List.mem_filterMap.mpr
  refine ⟨_, List.mem_flatMap.mpr ⟨ka, flags_mem ka, List.mem_map.mpr ⟨kb, flags_mem kb, rfl⟩⟩, ?_⟩
  simp only [ha, hg, Bool.true_and, ↓reduceIte]

theorem advanceLite_pivot {allow : State → Bool} {t : Nat} {ka kb : Bool}
    {a b : Word} {r ws : List Word} (hp : (a :: b :: r).Perm ws)
    (hrow : PivotRows goal a b)
    (hn : Novel mask goal t false true (a :: b :: r) (mix a b))
    (hg : allow (t, false, mix a b :: kept ka a (kept kb b ((ws.erase a).erase b))) = true)
    (ha : acceptLite (t, false, mix a b :: kept ka a (kept kb b ((ws.erase a).erase b))) = true) :
    (t, false, mix a b :: kept ka a (kept kb b ((ws.erase a).erase b))) ∈
      advanceLite allow (t + 2) true ws := by
  simp only [advanceLite, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  apply List.mem_flatMap.mpr
  refine ⟨a, take_head hp, List.mem_append_right _ ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, take_head (erasePerm hp), List.mem_append_left _ ?_⟩
  simp only [show 2 ≤ t + 2 by omega, decide_true, checkPivot_sound hrow, Bool.and_self,
    ↓reduceIte, isNovel_sound (novelTransfer hp hn)]
  apply List.mem_filterMap.mpr
  refine ⟨_, List.mem_flatMap.mpr ⟨ka, flags_mem ka, List.mem_map.mpr ⟨kb, flags_mem kb, rfl⟩⟩, ?_⟩
  simp only [ha, hg, Bool.true_and, ↓reduceIte]

theorem binaryComm (conj : Bool) (a b : Word) : binary conj a b = binary conj b a := by
  cases conj <;> simp [binary, Nat.land_comm, Nat.lor_comm]
end Pivot109931

namespace Pivot109931

abbrev Sample := Nat × Nat

def rowBit (w : Word) (r : Nat) : Bool :=
  if r % 2 = 0 then w.1.testBit (r / 2) else w.2.testBit (r / 2)

def raw : Word := (0, mask)

def sampleOK (p : Sample) : Bool :=
  (p.1 < 128 && p.2 < 128) && rowBit goal p.1 && !rowBit goal p.2

theorem rawBit (r : Nat) (hr : r < 128) : rowBit raw r = decide (r % 2 ≠ 0) := by
  have hlt : r / 2 < 64 := by omega
  unfold rowBit raw
  split
  · simp_all
  · rw [show mask = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [*]

theorem unaryBit (a : Word) (r : Nat) (hr : r < 128) :
    rowBit (unary mask a) r = !rowBit a r := by
  have hlt : r / 2 < 64 := by omega
  unfold rowBit unary
  have hbit : mask.testBit (r / 2) = true := by
    rw [show mask = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hlt]
  split <;> simp [Nat.testBit_xor, hbit]

theorem binaryBit (c : Bool) (a b : Word) (r : Nat) :
    rowBit (binary c a b) r =
      if c then rowBit a r && rowBit b r else rowBit a r || rowBit b r := by
  unfold rowBit binary
  cases c <;> split <;> simp [*, Nat.testBit_land, Nat.testBit_lor]

theorem mixBit (a b : Word) (r : Nat) (hr : r < 128) :
    rowBit (mix a b) r = ((rowBit raw r || rowBit a r) && rowBit b r) := by
  rw [rawBit _ hr]
  unfold rowBit mix
  split <;> simp [*, Nat.testBit_land]

def agree (p : Sample) (a : Word) : Prop := rowBit a p.1 = rowBit a p.2

theorem agreeKept {p : Sample} {b : Bool} {a : Word} {r : List Word}
    (ha : agree p a) (hr : ∀ w ∈ r, agree p w) : ∀ w ∈ kept b a r, agree p w := by
  cases b
  · exact hr
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ha
    · exact hr w hw

theorem agreeRun {t : Nat} {wait : Bool} {ws : List Word} {p : Sample}
    (run : MacroRun mask goal t wait ws) (hq : p.1 < 128 ∧ p.2 < 128)
    (hraw : wait = true → agree p raw) (hws : ∀ w ∈ ws, agree p w) : agree p goal := by
  induction run with
  | done => exact hws goal (by simp)
  | perm perm _ ih => exact ih hraw (fun w h => hws w (perm.mem_iff.mp h))
  | @one t before a r save _ _ ih =>
    apply ih hraw
    have ha := hws _ (List.mem_cons_self)
    have hz : agree p (unary mask a) := by
      unfold agree at ha ⊢
      rw [unaryBit _ _ hq.1, unaryBit _ _ hq.2, ha]
    exact agreeKept (b := true) hz (agreeKept (b := save) ha
      (fun w h => hws w (List.mem_cons_of_mem _ h)))
  | @two t before a b r c ka kb _ _ ih =>
    apply ih hraw
    have ha := hws _ (List.mem_cons_self)
    have hb := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz : agree p (binary c a b) := by
      unfold agree at ha hb ⊢
      rw [binaryBit, binaryBit, ha, hb]
    exact agreeKept (b := true) hz (agreeKept (b := ka) ha (agreeKept (b := kb) hb
      (fun w h => hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
  | @pivot t a b r ka kb _ _ _ ih =>
    apply ih (by simp)
    have ha := hws _ (List.mem_cons_self)
    have hb := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hx := hraw rfl
    have hz : agree p (mix a b) := by
      unfold agree at ha hb hx ⊢
      rw [mixBit _ _ _ hq.1, mixBit _ _ _ hq.2, ha, hb, hx]
    exact agreeKept (b := true) hz (agreeKept (b := ka) ha (agreeKept (b := kb) hb
      (fun w h => hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))

def covered (ps : List Sample) (pending : Bool) (ws : List Word) : Bool :=
  ps.all fun p => (kept pending raw ws).any fun w => rowBit w p.1 != rowBit w p.2

theorem covered_sound {ps : List Sample} {t : Nat} {wait : Bool} {ws : List Word}
    (hps : ps.all sampleOK = true) (h : MacroRun mask goal t wait ws) :
    covered ps wait ws = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hv := List.all_eq_true.mp hps p hp
  simp only [sampleOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
  by_contra hn
  have he : ∀ w ∈ kept wait raw ws, agree p w := by
    intro w hw
    by_contra hm
    apply hn
    exact List.any_eq_true.mpr ⟨w, hw, by simpa [agree] using hm⟩
  have hraw : wait = true → agree p raw := by
    rintro rfl
    exact he _ (by simp [kept])
  have hws : ∀ w ∈ ws, agree p w := by
    cases wait
    · exact he
    · exact fun w hw => he w (List.mem_cons_of_mem _ hw)
  have hm := agreeRun h hv.1.1 hraw hws
  simp [agree, hv.1.2, hv.2] at hm

end Pivot109931

namespace Pivot109931

def coreHash (z : Nat) : Nat := (z ^^^ (z >>> 9)) % 97

def CoreHints (table : Nat → List (List Nat)) (hints : Nat → Nat) : Prop :=
  ∀ t ≤ 9, ∀ row ∈ table t, ∀ z ∈ row, (hints t).testBit (coreHash z) = true

def coreListed (table : Nat → List (List Nat)) (t : Nat) (zs : List Nat) : Prop :=
  (table t).any (fun row => row.isPerm zs) = true

def liteGuard (table : Nat → List (List Nat)) (hints : Nat → Nat) (before : Bool)
    (s : State) : Bool :=
  let (t, p, ws) := s
  let newHigh := if before = true ∧ p = false then none else ws.head?.map Prod.snd
  let rem := t - 2 * p.toNat
  newHigh.all (fun z => (hints rem).testBit (coreHash z)) &&
  (table rem).any (fun zs =>
    newHigh.all (fun z => zs.contains z) &&
    (p || ws.all (fun w => zs.contains w.2)) &&
    zs.all (fun z => ws.any (fun w => w.2 == z)))

theorem liteGuard_sound {table : Nat → List (List Nat)} {hints : Nat → Nat}
    {t rem : Nat} {before p : Bool} {src tail : List Word} {w : Word} {zs : List Nat}
    (hp : src.Perm (w :: tail)) (ha : HighAdequate src zs)
    (hr : rem = remaining true t p) (bounded : rem ≤ 9) (valid : CoreHints table hints)
    (hg : coreListed table rem zs) (result : (before = true ∧ p = false) ∨ w.2 ∈ zs)
    (full : p = false → src.map Prod.snd ⊆ zs) :
    liteGuard table hints before (t, p, w :: tail) = true := by
  have ht : rem = t - 2 * p.toNat := by cases p <;> simpa [remaining, credit] using hr
  obtain ⟨row, hm, hperm⟩ := List.any_eq_true.mp hg
  have pr : row.Perm zs := List.isPerm_iff.mp hperm
  simp only [liteGuard]
  rw [← ht]
  simp only [Bool.and_eq_true]
  constructor
  · rcases result with pivot | present
    · simp [pivot]
    · have hin := pr.mem_iff.mpr present
      by_cases h : before = true ∧ p = false
      · simp [h]
      · simpa [h] using valid rem bounded row hm w.2 hin
  · refine List.any_eq_true.mpr ⟨row, hm, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, List.all_eq_true.mpr ?_⟩
    · rcases result with pivot | present
      · simp [pivot]
      · have hin := pr.mem_iff.mpr present
        by_cases h : before = true ∧ p = false <;> simp [h, hin]
    · cases p
      · simp only [Bool.false_or]
        apply List.all_eq_true.mpr
        intro a hac
        have mx : a.2 ∈ src.map Prod.snd :=
          List.mem_map.mpr ⟨a, hp.mem_iff.mpr hac, rfl⟩
        simp [pr.mem_iff.mpr (full rfl mx)]
      · simp
    · intro z hz
      have hsub := ha.2 (pr.mem_iff.mp hz)
      obtain ⟨a, hw, eq⟩ := List.mem_map.mp hsub
      exact List.any_eq_true.mpr ⟨a, hp.mem_iff.mp hw, by simp [eq]⟩

def sortLite (s : State) : State :=
  (s.1, s.2.1, s.2.2.insertionSort (fun a b => a.1 ≤ b.1))

def nextLite (table : Nat → List (List Nat)) (hints : Nat → Nat) (ps : List Sample)
    (s : State) : List State :=
  (advanceLite (fun z => liteGuard table hints s.2.1 z && covered ps z.2.1 z.2.2)
    s.1 s.2.1 s.2.2).map sortLite

inductive LiteWalk (next : State → List State) : State → Prop
  | done : LiteWalk next (0, false, [goal])
  | step {s z} : z ∈ next s → LiteWalk next z → LiteWalk next s

theorem ProjectedRun.toMacroRun {good t p ws n zs} (h : ProjectedRun good t p ws n zs) :
    MacroRun mask goal t p ws := by
  induction h with
  | done _ => exact .done
  | perm h _ ih => exact .perm h ih
  | one save fresh _ _ _ _ ih => exact .one save fresh ih
  | two c ka kb fresh _ _ _ _ ih => exact .two c ka kb fresh ih
  | pivot kh kk hrows fresh _ _ _ ih => exact .pivot kh kk hrows fresh ih

private theorem highResult {op : HighOp} {xs ys : List Nat} (h : HighStep op xs ys) :
    (match op with
    | .neg a => a ^^^ mask
    | .bin conj a b => highBin conj a b) ∈ ys := by
  cases h with
  | one _ _ p _ => exact p.mem_iff.mp (by simp)
  | two _ _ _ _ p _ => exact p.mem_iff.mp (by simp)

theorem lite_successor_guard {table : Nat → List (List Nat)} {hints : Nat → Nat}
    {t rem : Nat} {before pending : Bool} {orig r : List Word} {w : Word} {zs : List Nat}
    (valid : CoreHints table hints) (bound : rem ≤ 9)
    (h : ProjectedRun (coreListed table) t pending orig rem zs)
    (hp : orig.Perm (w :: r)) (tight : rem = remaining true t pending)
    (res : (before = true ∧ pending = false) ∨ w.2 ∈ zs) :
    liteGuard table hints before (t, pending, w :: r) = true :=
  liteGuard_sound hp h.adequate tight bound valid h.accepted res (fun z => h.high_full z tight)

theorem ProjectedRun.liteWalk {table : Nat → List (List Nat)} {hints : Nat → Nat}
    {ps : List Sample} (samplesOK : ps.all sampleOK = true) (valid : CoreHints table hints)
    {t p : Nat} {waiting : Bool} {src : List Word} {zs : List Nat}
    (h : ProjectedRun (coreListed table) t waiting src p zs) :
    ∀ ws, src.Perm ws → p = remaining true t waiting → p ≤ 9 →
      LiteWalk (nextLite table hints ps) (t, waiting, ws) := by
  induction h with
  | done _ =>
    intro ws p _ _
    rw [List.perm_singleton.mp p.symm]
    exact .done
  | perm hp _ ih =>
    intro ws p ht hb
    exact ih ws (hp.trans p) ht hb
  | @one t pending a r n zs zs' off save hn hop _ _ child ih =>
    intro ws hp tight bound
    obtain ⟨paid, exactNext⟩ := child.tight_step hop tight
    have present : (unary mask a).2 ∈ zs' :=
      highResult (HighChoice.of_cost_one (paid ▸ hop))
    have hnext := (keptPerm a save (erasePerm hp)).cons (unary mask a)
    have hm := MacroRun.perm hnext child.toMacroRun
    have hacc := acceptLite_sound hm
    have hb : n ≤ 9 := by omega
    have hg := lite_successor_guard (before := pending) valid hb child hnext exactNext (.inr present)
    have hallow := Bool.and_eq_true_iff.mpr ⟨hg, covered_sound samplesOK hm⟩
    exact .step (List.mem_map_of_mem (f := sortLite) (advanceLite_one hp hn hallow hacc))
      (ih _ (hnext.trans (List.perm_insertionSort _ _).symm) exactNext hb)
  | @two t pending a b r n zs zs' off conj ka kb hn hop _ _ child ih =>
    intro ws hp tight bound
    obtain ⟨paid, exactNext⟩ := child.tight_step hop tight
    have present : (binary conj a b).2 ∈ zs' := by
      have v := highResult (HighChoice.of_cost_one (paid ▸ hop))
      cases conj <;> exact v
    have hb : n ≤ 9 := by omega
    by_cases hab : a.1 ≤ b.1
    · have hnext := (keptPerm a ka (keptPerm b kb (erasePerm (erasePerm hp)))).cons (binary conj a b)
      have hm := MacroRun.perm hnext child.toMacroRun
      have hacc := acceptLite_sound hm
      have hg := lite_successor_guard (before := pending) valid hb child hnext exactNext (.inr present)
      have hallow := Bool.and_eq_true_iff.mpr ⟨hg, covered_sound samplesOK hm⟩
      exact .step (List.mem_map_of_mem (f := sortLite) (advanceLite_two hp hab hn hallow hacc))
        (ih _ (hnext.trans (List.perm_insertionSort _ _).symm) exactNext hb)
    · have p' : (b :: a :: r).Perm ws := (List.Perm.swap _ _ _).trans hp
      have hba : b.1 ≤ a.1 := le_of_not_ge hab
      have htail := (keptSwap (a := a) (b := b) ka kb r).trans
        (keptPerm b kb (keptPerm a ka (erasePerm (erasePerm p'))))
      have hnext : (binary conj a b :: kept ka a (kept kb b r)).Perm
          (binary conj b a :: kept kb b (kept ka a ((ws.erase b).erase a))) := by
        rw [← binaryComm conj a b]
        exact htail.cons _
      have hm := MacroRun.perm hnext child.toMacroRun
      have hacc := acceptLite_sound hm
      have ha' := novelTransfer (List.Perm.swap b a r) hn
      rw [binaryComm conj a b] at ha'
      have present' : (binary conj b a).2 ∈ zs' := by
        simpa only [binaryComm conj b a] using present
      have hg := lite_successor_guard (before := pending) valid hb child hnext exactNext (.inr present')
      have hallow := Bool.and_eq_true_iff.mpr ⟨hg, covered_sound samplesOK hm⟩
      exact .step (List.mem_map_of_mem (f := sortLite) (advanceLite_two p' hba ha' hallow hacc))
        (ih _ (hnext.trans (List.perm_insertionSort _ _).symm) exactNext hb)
  | @pivot t a b r n zs ka kb hrows hn _ _ child ih =>
    intro ws hp tight bound
    have exactNext : n = remaining true t false := by simpa [remaining, credit] using tight
    have hnext := (keptPerm a ka (keptPerm b kb (erasePerm (erasePerm hp)))).cons (mix a b)
    have hm := MacroRun.perm hnext child.toMacroRun
    have hacc := acceptLite_sound hm
    have hg := lite_successor_guard (before := true) valid bound child hnext exactNext (.inl ⟨rfl, rfl⟩)
    have hallow := Bool.and_eq_true_iff.mpr ⟨hg, covered_sound samplesOK hm⟩
    exact .step (List.mem_map_of_mem (f := sortLite) (advanceLite_pivot hp hrows hn hallow hacc))
      (ih _ (hnext.trans (List.perm_insertionSort _ _).symm) exactNext bound)

theorem LiteWalk.closed {next : State → List State} {listed : Nat → List State}
    {s : State} (h : LiteWalk next s)
    (successors : ∀ t, ∀ x ∈ listed t, ∀ z ∈ next x, z ∈ listed z.1)
    (noGoal : (0, false, [goal]) ∉ listed 0) (mem : s ∈ listed s.1) : False := by
  induction h with
  | done => exact noGoal mem
  | @step x z hm _ ih => exact ih (successors x.1 x mem z hm)

theorem no_macro_of_lite_core {table : Nat → List (List Nat)} {hints : Nat → Nat}
    {ps : List Sample} {listed : Nat → List State}
    (lower : GoalLower) (samplesOK : ps.all sampleOK = true) (valid : CoreHints table hints)
    (allows : ∀ used rem bank, HighReach used bank → HighRun rem bank →
      used + rem = 9 → coreListed table rem bank)
    (successors : ∀ t, ∀ x ∈ listed t, ∀ z ∈ nextLite table hints ps x, z ∈ listed z.1)
    (noGoal : (0, false, [goal]) ∉ listed 0)
    (root : (11, true, inputWords) ∈ listed 11) :
    ¬ MacroRun mask goal 11 true inputWords := by
  intro h
  obtain ⟨_, _, projected⟩ := h.highRoot lower allows
  exact (projected.liteWalk samplesOK valid inputWords (List.Perm.refl _)
    (by decide) (by decide)).closed successors noGoal root

end Pivot109931

namespace Pivot109931

open HighCert

def liteSamples : List Sample := [(82, 80), (92, 88), (56, 40), (76, 12), (82, 66), (82, 18), (81, 80), (112, 80), (104, 40), (56, 48), (92, 84), (96, 64)]
def liteHints : Nat → Nat
  | 0 => 137438953472
  | 1 => 19346356043869527744784578
  | 2 => 9961561741864024048998234306
  | 3 => 9961862792727306984585590986
  | 4 => 9961862792727306984854024330
  | 5 => 9961862792727289392667979914
  | 6 => 9961860430388874653424840840
  | 7 => 9942508171965614095035686920
  | 8 => 302231454903727892357128
  | 9 => 302231454903659172872192
  | _ => 0

theorem liteSamplesOK : liteSamples.all sampleOK = true := by decide +kernel

theorem liteHintsOK : CoreHints highBanks liteHints := by
  intro t ht
  have h : (highBanks t).all
      (fun row => row.all (fun z => (liteHints t).testBit (coreHash z))) = true := by
    interval_cases t <;> decide +kernel
  intro row hr z hz
  exact List.all_eq_true.mp (List.all_eq_true.mp h row hr) z hz

private def w0 : Word := (0x8888888888888888, 0x8888888888888888)
private def w1 : Word := (0xaa00aa00aa00aa00, 0xff00ff00ff00ff00)
private def w2 : Word := (0xaa80aa8000000000, 0xffc0ffc000000000)
private def w3 : Word := (0xaa80aa80aa80aa80, 0xffc0ffc0ffc0ffc0)
private def w4 : Word := (0xaaaa000000000000, 0xffff000000000000)
private def w5 : Word := (0xaaaaaa00aa00aa00, 0xffffff00ff00ff00)
private def w6 : Word := (0xaaaaaa80aaaaaa80, 0xffffffc0ffffffc0)
private def w7 : Word := (0xaaaaaaaa00000000, 0xffffffff00000000)
private def w8 : Word := (0xaaaaaaaaa8a80000, 0xfffffffff8f80000)
private def w9 : Word := (0xaaaaaaaaaaaaaaaa, 0xaaaaaaaaaaaaaaaa)
private def w10 : Word := (0xc000c000c000c000, 0xff00ff00ff00ff00)
private def w11 : Word := (0xc0c0c0c000000000, 0xffc0ffc000000000)
private def w12 : Word := (0xc0c0c0c000000000, 0xffffffff00000000)
private def w13 : Word := (0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0c0c0c0c0)
private def w14 : Word := (0xcccccccccccccccc, 0xcccccccccccccccc)
private def w15 : Word := (0xf0f0f0f0f0f0f0f0, 0xf0f0f0f0f0f0f0f0)
private def w16 : Word := (0xf8c0f8c0f8c0f8c0, 0xf8c0f8c0f8c0f8c0)
private def w17 : Word := (0xf8f80000f8f80000, 0xf8f80000f8f80000)
private def w18 : Word := (0xf8f8f8f8f8f8f8f8, 0xf8f8f8f8f8f8f8f8)
private def w19 : Word := (0xfafaaaaaf8f80000, 0xfffffffff8f80000)
private def w20 : Word := (0xff00000000000000, 0xff00ff00ff00ff00)
private def w21 : Word := (0xff000000ff000000, 0xff00ff00ff00ff00)
private def w22 : Word := (0xff00ff00ff00ff00, 0xff00ff00ff00ff00)
private def w23 : Word := (0xffaaff00ff00ff00, 0xffffff00ff00ff00)
private def w24 : Word := (0xffc0000000000000, 0xffc0ffc000000000)
private def w25 : Word := (0xffc00000ffc00000, 0xffc00000ffc00000)
private def w26 : Word := (0xffc00000ffc00000, 0xffc0ffc0ffc0ffc0)
private def w27 : Word := (0xffc0ffc000000000, 0xffc0ffc000000000)
private def w28 : Word := (0xffc0ffc0ffc0ffc0, 0xffc0ffc0ffc0ffc0)
private def w29 : Word := (0xffff000000000000, 0xffff000000000000)
private def w30 : Word := (0xffff000000000000, 0xffffffff00000000)
private def w31 : Word := (0xffff0000ff000000, 0xffffff00ff00ff00)
private def w32 : Word := (0xffff0000ffff0000, 0xffff0000ffff0000)
private def w33 : Word := (0xffffaa80ffff0000, 0xffffffc0ffff0000)
private def w34 : Word := (0xffffaa80ffffaa80, 0xffffffc0ffffffc0)
private def w35 : Word := (0xffffc0c0c0c0c0c0, 0xffffc0c0c0c0c0c0)
private def w36 : Word := (0xffffc0c0ffff0000, 0xffffffc0ffff0000)
private def w37 : Word := (0xffffff00ff00ff00, 0xffffff00ff00ff00)
private def w38 : Word := (0xffffffc000000000, 0xffffffc000000000)
private def w39 : Word := (0xffffffc0ffc0ffc0, 0xffffffc0ffc0ffc0)
private def w40 : Word := (0xffffffc0ffff0000, 0xffffffc0ffff0000)
private def w41 : Word := (0xffffffc0ffffffc0, 0xffffffc0ffffffc0)
private def w42 : Word := (0xffffffff00000000, 0xffffffff00000000)
private def w43 : Word := (0xfffffffff8f80000, 0xfffffffff8f80000)
def liteCodes : Nat → List (Nat × Bool × List Word)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => [(44632, false, [w13, w19, w22, w32, w42]), (17621, true, [w9, w22, w35, w43])]
  | 5 => [(46563, false, [w1, w13, w17, w22, w32, w42]), (24660, false, [w7, w13, w17, w22, w32, w42]), (14776, false, [w8, w14, w15, w22, w32, w42]), (32944, false, [w9, w14, w15, w25, w34, w42]), (11307, false, [w9, w14, w15, w26, w32, w38]), (21480, false, [w9, w14, w15, w26, w40, w42]), (13919, false, [w9, w14, w15, w28, w30, w40]), (28924, false, [w9, w14, w15, w28, w33, w42]), (48571, false, [w9, w14, w15, w28, w36, w42]), (37001, false, [w14, w15, w19, w22, w32, w42]), (8650, true, [w9, w13, w22, w29, w43]), (7356, true, [w9, w17, w22, w35, w42])]
  | 6 => [(18968, false, [w0, w5, w14, w15, w32, w37, w42]), (25261, false, [w0, w7, w14, w15, w23, w32, w42]), (30124, false, [w0, w7, w14, w15, w32, w37, w42]), (12555, false, [w1, w13, w18, w22, w32, w42]), (38932, false, [w1, w14, w15, w17, w22, w32, w42]), (53548, false, [w2, w9, w14, w15, w28, w32, w42]), (18376, false, [w3, w9, w14, w15, w25, w32, w42]), (49807, false, [w6, w9, w14, w15, w28, w32, w42]), (56173, false, [w7, w13, w18, w22, w32, w42]), (17029, false, [w7, w14, w15, w17, w22, w32, w42]), (34023, false, [w9, w11, w14, w15, w28, w32, w42]), (484, false, [w9, w14, w15, w24, w28, w32, w42]), (25976, false, [w9, w14, w15, w26, w27, w32, w42]), (32403, false, [w9, w14, w15, w26, w32, w41, w42]), (18415, false, [w9, w14, w15, w27, w28, w30, w32]), (57896, false, [w9, w14, w15, w28, w32, w34, w42]), (9127, true, [w9, w13, w14, w15, w25, w38]), (40121, true, [w9, w13, w16, w28, w32, w42]), (63906, true, [w9, w13, w17, w22, w29, w42]), (18739, true, [w9, w13, w17, w28, w32, w42]), (5794, true, [w9, w13, w18, w32, w37, w42]), (64254, true, [w9, w13, w22, w32, w42, w43]), (12197, true, [w9, w14, w15, w22, w25, w38]), (1019, true, [w9, w14, w15, w22, w29, w43]), (17892, true, [w9, w14, w15, w25, w28, w38]), (47705, true, [w9, w14, w15, w25, w32, w38]), (54646, true, [w9, w14, w15, w25, w38]), (22101, true, [w9, w14, w15, w25, w38, w41]), (30070, true, [w9, w14, w15, w25, w38, w42]), (9427, true, [w9, w14, w16, w28, w32, w42]), (31928, true, [w9, w18, w22, w32, w35, w42])]
  | 7 => [(55963, false, [w0, w1, w13, w15, w22, w32, w42]), (3669, false, [w0, w1, w14, w15, w22, w29, w32, w42]), (48001, false, [w0, w4, w7, w14, w15, w22, w32, w42]), (34060, false, [w0, w7, w13, w15, w22, w32, w42]), (47287, false, [w0, w7, w14, w15, w22, w29, w32, w42]), (4924, false, [w1, w14, w15, w18, w22, w32, w42]), (50269, false, [w3, w9, w14, w15, w28, w32, w42]), (16295, false, [w5, w9, w14, w15, w32, w37, w42]), (22588, false, [w7, w9, w14, w15, w23, w32, w42]), (6388, false, [w7, w9, w14, w15, w28, w32, w42]), (27451, false, [w7, w9, w14, w15, w32, w37, w42]), (48542, false, [w7, w14, w15, w18, w22, w32, w42]), (32175, false, [w9, w12, w14, w15, w28, w32, w42]), (28194, false, [w9, w14, w15, w26, w28, w32, w42]), (32811, false, [w9, w14, w15, w28, w30, w32, w42]), (53874, false, [w9, w14, w15, w30, w32, w37, w42]), (38070, false, [w9, w14, w15, w31, w32, w37, w42]), (49202, true, [w0, w9, w13, w15, w32, w37, w42]), (8292, true, [w0, w9, w13, w17, w22, w32, w42]), (45500, true, [w0, w9, w13, w18, w28, w32, w42]), (14806, true, [w0, w9, w14, w18, w28, w32, w42]), (9815, true, [w0, w9, w15, w22, w32, w35, w42]), (30223, true, [w9, w13, w14, w15, w25, w41, w42]), (34079, true, [w9, w13, w14, w15, w28, w32, w38]), (12388, true, [w9, w13, w14, w15, w32, w39, w42]), (2352, true, [w9, w13, w14, w17, w22, w32, w42]), (39560, true, [w9, w13, w14, w18, w28, w32, w42]), (36107, true, [w9, w13, w15, w17, w22, w32, w42]), (7794, true, [w9, w13, w15, w18, w28, w32, w42]), (53468, true, [w9, w13, w17, w18, w22, w32, w42]), (13044, true, [w9, w13, w17, w22, w32, w42]), (7803, true, [w9, w13, w18, w22, w28, w32, w42]), (22957, true, [w9, w13, w18, w22, w29, w32, w42]), (50252, true, [w9, w13, w18, w28, w32, w42]), (56275, true, [w9, w14, w15, w17, w22, w29, w42]), (42621, true, [w9, w14, w15, w18, w28, w32, w42]), (63684, true, [w9, w14, w15, w18, w32, w37, w42]), (33293, true, [w9, w14, w15, w22, w25, w41, w42]), (37149, true, [w9, w14, w15, w22, w28, w32, w38]), (15458, true, [w9, w14, w15, w22, w32, w39, w42]), (56623, true, [w9, w14, w15, w22, w32, w42, w43]), (38988, true, [w9, w14, w15, w25, w28, w41, w42]), (3280, true, [w9, w14, w15, w25, w32, w41, w42]), (10221, true, [w9, w14, w15, w25, w41, w42]), (14077, true, [w9, w14, w15, w28, w32, w38]), (47053, true, [w9, w14, w15, w28, w32, w38, w41]), (55022, true, [w9, w14, w15, w28, w32, w38, w42]), (21153, true, [w9, w14, w15, w28, w32, w39, w42]), (17309, true, [w9, w14, w15, w28, w32, w40, w42]), (36307, true, [w9, w14, w15, w29, w32, w39, w42]), (65280, true, [w9, w14, w15, w32, w35, w39, w42]), (42216, true, [w9, w14, w15, w32, w37, w39, w42]), (57907, true, [w9, w14, w15, w32, w39, w42]), (42630, true, [w9, w14, w18, w22, w28, w32, w42]), (19558, true, [w9, w14, w18, w28, w32, w42])]
  | 8 => [(25269, false, [w0, w1, w14, w15, w22, w32, w42]), (3366, false, [w0, w7, w14, w15, w22, w32, w42]), (42598, false, [w1, w9, w13, w14, w15, w22, w32, w42]), (996, false, [w1, w9, w14, w15, w22, w29, w32, w42]), (45328, false, [w4, w7, w9, w14, w15, w22, w32, w42]), (20695, false, [w7, w9, w13, w14, w15, w22, w32, w42]), (44614, false, [w7, w9, w14, w15, w22, w29, w32, w42]), (47993, false, [w9, w10, w13, w14, w15, w22, w32, w42]), (46482, false, [w9, w12, w13, w14, w15, w22, w32, w42]), (3374, false, [w9, w13, w14, w15, w21, w22, w32, w42]), (47118, false, [w9, w13, w14, w15, w22, w30, w32, w42]), (4207, false, [w9, w14, w15, w20, w22, w29, w32, w42]), (27293, false, [w9, w14, w15, w21, w22, w29, w32, w42]), (17447, true, [w0, w9, w13, w14, w15, w28, w32, w42]), (29113, true, [w0, w9, w13, w14, w18, w22, w32, w42]), (62868, true, [w0, w9, w13, w15, w18, w22, w32, w42]), (51211, true, [w0, w9, w13, w15, w22, w28, w32, w42]), (844, true, [w0, w9, w13, w15, w22, w29, w32, w42]), (28139, true, [w0, w9, w13, w15, w28, w32, w42]), (39805, true, [w0, w9, w13, w18, w22, w32, w42]), (661, true, [w0, w9, w14, w15, w17, w22, w32, w42]), (20517, true, [w0, w9, w14, w15, w22, w28, w32, w42]), (41580, true, [w0, w9, w14, w15, w22, w32, w37, w42]), (62966, true, [w0, w9, w14, w15, w28, w32, w42]), (62429, true, [w0, w9, w14, w15, w29, w32, w37, w42]), (18508, true, [w0, w9, w14, w15, w32, w37, w42]), (56928, true, [w9, w13, w14, w15, w18, w22, w32, w42]), (23877, true, [w9, w13, w14, w15, w22, w32, w35, w42]), (813, true, [w9, w13, w14, w15, w22, w32, w37, w42]), (19073, true, [w9, w13, w14, w15, w25, w28, w32, w42]), (48748, true, [w9, w13, w14, w15, w27, w28, w32, w42]), (599, true, [w9, w13, w14, w15, w28, w29, w32, w42]), (55175, true, [w9, w13, w14, w15, w28, w32, w41, w42]), (21662, true, [w9, w13, w14, w15, w29, w32, w37, w42]), (43262, true, [w9, w13, w14, w15, w32, w37, w42]), (33865, true, [w9, w13, w14, w18, w22, w32, w42]), (2099, true, [w9, w13, w15, w18, w22, w32, w42]), (44557, true, [w9, w13, w18, w22, w32, w42]), (45837, true, [w9, w14, w15, w17, w18, w22, w32, w42]), (5413, true, [w9, w14, w15, w17, w22, w32, w42]), (15326, true, [w9, w14, w15, w18, w22, w29, w32, w42]), (22143, true, [w9, w14, w15, w22, w25, w28, w32, w42]), (51818, true, [w9, w14, w15, w22, w27, w28, w32, w42]), (3669, true, [w9, w14, w15, w22, w28, w29, w32, w42]), (58245, true, [w9, w14, w15, w22, w28, w32, w41, w42]), (47796, true, [w9, w14, w15, w22, w29, w32, w35, w42]), (3875, true, [w9, w14, w15, w22, w32, w35, w42]), (64592, true, [w9, w14, w15, w25, w28, w32, w42]), (28746, true, [w9, w14, w15, w27, w28, w32, w42]), (46118, true, [w9, w14, w15, w28, w29, w32, w42]), (35173, true, [w9, w14, w15, w28, w32, w41, w42])]
  | 9 => [(22596, false, [w1, w9, w14, w15, w22, w32, w42]), (693, false, [w7, w9, w14, w15, w22, w32, w42]), (48893, false, [w9, w14, w15, w21, w22, w32, w42]), (27116, false, [w9, w14, w15, w22, w30, w32, w42]), (11752, true, [w0, w9, w13, w14, w15, w22, w32, w42]), (22444, true, [w0, w9, w13, w15, w22, w32, w42]), (32174, true, [w0, w9, w14, w15, w18, w22, w32, w42]), (35671, true, [w0, w9, w14, w15, w22, w29, w32, w42]), (45271, true, [w9, w13, w14, w15, w22, w28, w32, w42]), (60425, true, [w9, w13, w14, w15, w22, w29, w32, w42]), (22199, true, [w9, w13, w14, w15, w28, w32, w42]), (36926, true, [w9, w14, w15, w18, w22, w32, w42]), (25269, true, [w9, w14, w15, w22, w28, w32, w42]), (24732, true, [w9, w14, w15, w22, w29, w32, w37, w42]), (46332, true, [w9, w14, w15, w22, w32, w37, w42]), (2197, true, [w9, w14, w15, w28, w32, w42]), (1660, true, [w9, w14, w15, w29, w32, w37, w42]), (23260, true, [w9, w14, w15, w32, w37, w42])]
  | 10 => [(57271, true, [w0, w9, w14, w15, w22, w32, w42]), (16504, true, [w9, w13, w14, w15, w22, w32, w42]), (40423, true, [w9, w14, w15, w22, w29, w32, w42])]
  | _ => []

def liteKeys (t : Nat) : List (Nat × Bool × List Word) :=
  if t = 11 then [(62023, true, inputWords)] else liteCodes t

def liteRows (t : Nat) : List State := (liteKeys t).map fun (_, p, ws) => (t, p, ws)

def liteHash (p : Bool) (ws : List Word) : Nat :=
  (ws.foldl (fun r w => r + ((w.1 + 19 * w.2) % 65521)^2) p.toNat) % 65521

def liteHas (z : State) : Bool :=
  let key := liteHash z.2.1 z.2.2
  (liteKeys z.1).any fun (k, p, ws) => k == key && p == z.2.1 && ws == z.2.2

theorem liteHas_mem (z : State) (h : liteHas z = true) : z ∈ liteRows z.1 := by
  obtain ⟨⟨k, p, ws⟩, hm, hkey⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hkey
  exact List.mem_map.mpr ⟨(k, p, ws), hm, by simp [hkey.1.2, hkey.2]⟩

def liteNext := nextLite highBanks liteHints liteSamples

def liteCase (t i : Nat) : Bool :=
  ((liteRows t)[i]?).all fun x => (liteNext x).all liteHas

theorem liteRoot : (11, true, inputWords) ∈ liteRows 11 := by decide +kernel
theorem liteNoGoal : (0, false, [goal]) ∉ liteRows 0 := by decide +kernel

open Donor0.PEqualNP.Outside.V_meta_77310__k10_aux

section
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem liteSpan (t n i : Nat) (h : span (liteCase t) n i = true) :
    ∀ j, i ≤ j → j < i+n → liteCase t j = true := span_ok h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer4 : ∀ i, 0 ≤ i → i < (liteRows 4).length → liteCase 4 i = true :=
  (liteSpan 4 2 0 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer5 : ∀ i, 0 ≤ i → i < (liteRows 5).length → liteCase 5 i = true :=
  (range_split (liteSpan 5 4 0 (by decide +kernel)) (range_split (liteSpan 5 4 4 (by decide +kernel)) (liteSpan 5 4 8 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer6 : ∀ i, 0 ≤ i → i < (liteRows 6).length → liteCase 6 i = true :=
  (range_split (range_split (range_split (liteSpan 6 4 0 (by decide +kernel)) (liteSpan 6 4 4 (by decide +kernel))) (range_split (liteSpan 6 4 8 (by decide +kernel)) (liteSpan 6 4 12 (by decide +kernel)))) (range_split (range_split (liteSpan 6 4 16 (by decide +kernel)) (liteSpan 6 4 20 (by decide +kernel))) (range_split (liteSpan 6 4 24 (by decide +kernel)) (liteSpan 6 3 28 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer7 : ∀ i, 0 ≤ i → i < (liteRows 7).length → liteCase 7 i = true :=
  (range_split (range_split (range_split (liteSpan 7 4 0 (by decide +kernel)) (range_split (liteSpan 7 4 4 (by decide +kernel)) (liteSpan 7 4 8 (by decide +kernel)))) (range_split (range_split (liteSpan 7 4 12 (by decide +kernel)) (liteSpan 7 4 16 (by decide +kernel))) (range_split (liteSpan 7 4 20 (by decide +kernel)) (liteSpan 7 4 24 (by decide +kernel))))) (range_split (range_split (liteSpan 7 4 28 (by decide +kernel)) (range_split (liteSpan 7 4 32 (by decide +kernel)) (liteSpan 7 4 36 (by decide +kernel)))) (range_split (range_split (liteSpan 7 4 40 (by decide +kernel)) (liteSpan 7 4 44 (by decide +kernel))) (range_split (liteSpan 7 4 48 (by decide +kernel)) (liteSpan 7 3 52 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer8 : ∀ i, 0 ≤ i → i < (liteRows 8).length → liteCase 8 i = true :=
  (range_split (range_split (range_split (liteSpan 8 4 0 (by decide +kernel)) (range_split (liteSpan 8 4 4 (by decide +kernel)) (liteSpan 8 4 8 (by decide +kernel)))) (range_split (liteSpan 8 4 12 (by decide +kernel)) (range_split (liteSpan 8 4 16 (by decide +kernel)) (liteSpan 8 4 20 (by decide +kernel))))) (range_split (range_split (liteSpan 8 4 24 (by decide +kernel)) (range_split (liteSpan 8 4 28 (by decide +kernel)) (liteSpan 8 4 32 (by decide +kernel)))) (range_split (range_split (liteSpan 8 4 36 (by decide +kernel)) (liteSpan 8 4 40 (by decide +kernel))) (range_split (liteSpan 8 4 44 (by decide +kernel)) (liteSpan 8 3 48 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer9 : ∀ i, 0 ≤ i → i < (liteRows 9).length → liteCase 9 i = true :=
  (range_split (range_split (liteSpan 9 4 0 (by decide +kernel)) (liteSpan 9 4 4 (by decide +kernel))) (range_split (liteSpan 9 4 8 (by decide +kernel)) (range_split (liteSpan 9 4 12 (by decide +kernel)) (liteSpan 9 2 16 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer10 : ∀ i, 0 ≤ i → i < (liteRows 10).length → liteCase 10 i = true :=
  (liteSpan 10 3 0 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteLayer11 : ∀ i, 0 ≤ i → i < (liteRows 11).length → liteCase 11 i = true :=
  (liteSpan 11 1 0 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteCases (t i : Nat) (hi : i < (liteRows t).length) : liteCase t i = true := by
  by_cases h : t ≤ 11
  · interval_cases t <;> first
    | exact liteLayer4 i (Nat.zero_le _) hi
    | exact liteLayer5 i (Nat.zero_le _) hi
    | exact liteLayer6 i (Nat.zero_le _) hi
    | exact liteLayer7 i (Nat.zero_le _) hi
    | exact liteLayer8 i (Nat.zero_le _) hi
    | exact liteLayer9 i (Nat.zero_le _) hi
    | exact liteLayer10 i (Nat.zero_le _) hi
    | exact liteLayer11 i (Nat.zero_le _) hi
    | simp [liteRows, liteKeys, liteCodes] at hi
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 12 := ⟨t - 12, by omega⟩
    simp [liteRows, liteKeys, liteCodes] at hi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem liteSuccessors : ∀ t, ∀ x ∈ liteRows t, ∀ z ∈ liteNext x, z ∈ liteRows z.1 := by
  intro t x hx z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h := liteCases t i hi
  simp only [liteCase, List.getElem?_eq_getElem hi, Option.all_some] at h
  exact liteHas_mem z (List.all_eq_true.mp h z hz)

end
end Pivot109931

namespace Pivot109931.HighCert

theorem highGood_of_reach :
    ∀ used rem bank, HighReach used bank → HighRun rem bank → used + rem = 9 →
      hgood highBanks rem bank = true :=
  highGood_induction highPairsOK highCutNo highGoodBlocks (by decide +kernel)

end Pivot109931.HighCert

open PEqualNP.MetaComplexity in
theorem numLower : ∀ t : ℕ,
    HasCircuitSize 7 Shape109931.target t → 12 ≤ t :=
  Pivot109931.twelve_of_no_run Pivot109931.cofactorLower
    (Pivot109931.no_macro_of_lite_core Pivot109931.cofactorLower
      Pivot109931.liteSamplesOK Pivot109931.liteHintsOK
      Pivot109931.HighCert.highGood_of_reach Pivot109931.liteSuccessors
      Pivot109931.liteNoGoal Pivot109931.liteRoot)

end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def upperCircuit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

private def upperTable : ℕ :=
  0xFFFFFFFFFEEEF000 * 2 ^ 64 + 0xFFC0F00000000000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numUpper : HasCircuitSize 7 (fun x => upperTable.testBit (tableIndex x)) 12 := by
  refine ⟨upperCircuit, by simp [FanInTwo, upperCircuit], by decide, ?_⟩
  have checked : ∀ a b c d e f g : Bool,
      let x : Fin 7 → Bool := ![a, b, c, d, e, f, g]
      upperCircuit.eval (List.ofFn x) = upperTable.testBit (tableIndex x) := by decide +kernel
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using checked (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end Upper

end PEqualNP.Outside.V_meta_109931__k12

theorem PEqualNP.Outside.V_meta_109931__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073691656192 * 2 ^ 64 + 18428993557990735872) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073691656192 * 2 ^ 64 + 18428993557990735872) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109931__k12.Upper.numUpper, PEqualNP.Outside.V_meta_109931__k12.Lower.numLower⟩
