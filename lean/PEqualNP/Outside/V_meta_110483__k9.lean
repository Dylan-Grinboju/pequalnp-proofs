import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110483__k9

namespace Lower

section SolStructural

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def solWiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem solWiresFromAppend (gs gs' : List Gate) (w : List Bool) :
    solWiresFrom (gs ++ gs') w = solWiresFrom gs' (solWiresFrom gs w) := by
  simp [solWiresFrom, List.foldl_append]

private theorem solWiresFromPrefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, solWiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [solWiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : solWiresFrom (g :: gs) w
        = solWiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

private theorem solWiresFromLength (gs : List Gate) (w : List Bool) :
    (solWiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := solWiresFromPrefix gs w
  rw [ht]; simp [hl]

def SolGateOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem solGetDSnocNe {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem solGetDSnocEq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

section SolSupport
variable {n : ℕ}

def solGateSupport (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

private theorem solMemFoldrUnion (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

private theorem solMemGateSupport (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ solGateSupport L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  solMemFoldrUnion _ _ _

def solSupportsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [solGateSupport L g]) L

def solInputSupports (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def SolWireAgreement (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

private theorem solAgreeWiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), SolWireAgreement x y L w w' →
      SolWireAgreement x y (solSupportsFrom gs L) (solWiresFrom gs w) (solWiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [solGateSupport L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [solGetDSnocEq] at hj
      rw [h1, solGetDSnocEq, h2, solGetDSnocEq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((solMemGateSupport L g i).2 ⟨a, ha, hi⟩))
    · rw [solGetDSnocNe _ _ _ _ hjl] at hj
      rw [solGetDSnocNe _ _ _ _ (by omega), solGetDSnocNe _ _ _ _ (by omega)]
      exact h3 j hj

private theorem solAgreeInputs (x y : Fin n → Bool) :
    SolWireAgreement x y (solInputSupports n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [solInputSupports], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [solInputSupports, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end SolSupport

def solNormalizeGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private theorem solNormalizeGateEval (g : Gate) (F : ℕ → Bool) :
    (solNormalizeGate g).op.eval ((solNormalizeGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [solNormalizeGate]
  cases inputs <;> simp [GateOp.eval]

def SolNormalizedGateOk (g : Gate) : Prop := SolGateOk g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private theorem solNormalizeGateOk (g : Gate) (h : SolGateOk g) : SolNormalizedGateOk (solNormalizeGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [solNormalizeGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [solNormalizeGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [solNormalizeGate] <;> omega

private theorem solWiresFromNormalized (gs : List Gate) : ∀ w : List Bool,
    solWiresFrom (gs.map solNormalizeGate) w = solWiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : solWiresFrom ((g :: gs).map solNormalizeGate) w = solWiresFrom (gs.map solNormalizeGate)
        (w ++ [(solNormalizeGate g).op.eval ((solNormalizeGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : solWiresFrom (g :: gs) w
        = solWiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, solNormalizeGateEval, ih]

inductive SolWireStatus : Type
  | const (c : Bool)
  | wire (j : ℕ)

def SolWireStatus.val (w : List Bool) : SolWireStatus → Bool
  | SolWireStatus.const c => c
  | SolWireStatus.wire j => w.getD j false

def SolWireStatus.Valid (m : ℕ) : SolWireStatus → Prop
  | SolWireStatus.const _ => True
  | SolWireStatus.wire j => j < m

def solSimplifyNot (m : ℕ) : List SolWireStatus → Option Gate × SolWireStatus
  | [] => (none, SolWireStatus.const true)
  | SolWireStatus.const c :: _ => (none, SolWireStatus.const (!c))
  | SolWireStatus.wire j :: _ => (some ⟨GateOp.not, [j]⟩, SolWireStatus.wire m)

def solSimplifyAnd (m : ℕ) : List SolWireStatus → Option Gate × SolWireStatus
  | [] => (none, SolWireStatus.const true)
  | [SolWireStatus.const c] => (none, SolWireStatus.const c)
  | [SolWireStatus.wire j] => (none, SolWireStatus.wire j)
  | [SolWireStatus.const c, SolWireStatus.const d] => (none, SolWireStatus.const (c && d))
  | [SolWireStatus.const c, SolWireStatus.wire j] => (none, bif c then SolWireStatus.wire j else SolWireStatus.const false)
  | [SolWireStatus.wire j, SolWireStatus.const c] => (none, bif c then SolWireStatus.wire j else SolWireStatus.const false)
  | [SolWireStatus.wire j, SolWireStatus.wire k] => (some ⟨GateOp.and, [j, k]⟩, SolWireStatus.wire m)
  | _ => (none, SolWireStatus.const false)

def solSimplifyOr (m : ℕ) : List SolWireStatus → Option Gate × SolWireStatus
  | [] => (none, SolWireStatus.const false)
  | [SolWireStatus.const c] => (none, SolWireStatus.const c)
  | [SolWireStatus.wire j] => (none, SolWireStatus.wire j)
  | [SolWireStatus.const c, SolWireStatus.const d] => (none, SolWireStatus.const (c || d))
  | [SolWireStatus.const c, SolWireStatus.wire j] => (none, bif c then SolWireStatus.const true else SolWireStatus.wire j)
  | [SolWireStatus.wire j, SolWireStatus.const c] => (none, bif c then SolWireStatus.const true else SolWireStatus.wire j)
  | [SolWireStatus.wire j, SolWireStatus.wire k] => (some ⟨GateOp.or, [j, k]⟩, SolWireStatus.wire m)
  | _ => (none, SolWireStatus.const false)

def solSimplify (op : GateOp) (m : ℕ) (ins : List SolWireStatus) : Option Gate × SolWireStatus :=
  match op with
  | GateOp.and => solSimplifyAnd m ins
  | GateOp.or => solSimplifyOr m ins
  | GateOp.not => solSimplifyNot m ins
  | _ => (none, SolWireStatus.const false)

private theorem solSimplifyOk (op : GateOp) (m : ℕ) (ins : List SolWireStatus) :
    ∀ g ∈ (solSimplify op m ins).1, SolGateOk g := by
  intro g hg
  cases op <;> simp only [solSimplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [solSimplifyAnd] at hg <;> (subst hg; simp [SolGateOk])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [solSimplifyOr] at hg <;> (subst hg; simp [SolGateOk])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [solSimplifyNot] at hg <;> (subst hg; simp [SolGateOk])
  · simp at hg
  · simp at hg

private theorem solSimplifyCount (op : GateOp) (m : ℕ) (ins : List SolWireStatus)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, SolWireStatus.const c ∈ ins) :
    (solSimplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [solSimplify, solSimplifyAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [solSimplify, solSimplifyOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [solSimplify, solSimplifyNot]

private theorem solSimplifySound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List SolWireStatus) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((solSimplify op w.length ins).2).Valid (w.length + (solSimplify op w.length ins).1.toList.length) ∧
    ((solSimplify op w.length ins).2).val (solWiresFrom (solSimplify op w.length ins).1.toList w)
      = op.eval (ins.map (SolWireStatus.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [solSimplify, solSimplifyAnd, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval]
    · cases a <;> simp_all [solSimplify, solSimplifyAnd, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval, solWiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [solSimplify, solSimplifyAnd, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval, solWiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [solSimplify, solSimplifyOr, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval]
    · cases a <;> simp_all [solSimplify, solSimplifyOr, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval, solWiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [solSimplify, solSimplifyOr, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval, solWiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [solSimplify, solSimplifyNot, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval]
    · cases a <;> simp_all [solSimplify, solSimplifyNot, SolWireStatus.Valid, SolWireStatus.val, GateOp.eval, solWiresFrom]

def solEliminateStep (n : ℕ) (acc : List SolWireStatus × List Gate) (g : Gate) : List SolWireStatus × List Gate :=
  (acc.1 ++ [(solSimplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).2],
    acc.2 ++ (solSimplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).1.toList)

def solEliminate (n : ℕ) (gs : List Gate) (acc : List SolWireStatus × List Gate) : List SolWireStatus × List Gate :=
  gs.foldl (solEliminateStep n) acc

private theorem solGetDSnocLength {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

private theorem solEliminateGetD (n k : ℕ) (d : SolWireStatus) (gs : List Gate) : ∀ acc : List SolWireStatus × List Gate,
    k < acc.1.length → (solEliminate n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : solEliminate n (g :: gs) acc = solEliminate n gs (solEliminateStep n acc g) := rfl
    rw [h3, ih (solEliminateStep n acc g) (by simp [solEliminateStep]; omega)]
    exact solGetDSnocNe _ _ _ _ (by omega)

private theorem solOptionLengthLe {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

private theorem solEliminateOk (n : ℕ) (gs : List Gate) : ∀ acc : List SolWireStatus × List Gate,
    (∀ g ∈ acc.2, SolGateOk g) → ∀ g ∈ (solEliminate n gs acc).2, SolGateOk g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (solEliminateStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact solSimplifyOk _ _ _ g' (by simpa using h1)

private theorem solEliminateLength (n : ℕ) (gs : List Gate) : ∀ acc : List SolWireStatus × List Gate,
    (solEliminate n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [solEliminate]
  | cons g gs ih =>
    intro acc
    have h1 := ih (solEliminateStep n acc g)
    have h2 : (solEliminateStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [solEliminateStep, List.length_append]
      have := solOptionLengthLe (solSimplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).1
      omega
    have h3 : solEliminate n (g :: gs) acc = solEliminate n gs (solEliminateStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

private theorem solEliminateLengthLt (n k : ℕ) (gs : List Gate) : ∀ acc : List SolWireStatus × List Gate,
    (∀ g ∈ gs, SolNormalizedGateOk g) → k < acc.1.length → (∃ c, acc.1.getD k (SolWireStatus.const false) = SolWireStatus.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (solEliminate n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : solEliminate n (g :: gs) acc = solEliminate n gs (solEliminateStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (solSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).1 = none := by
        apply solSimplifyCount
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (solEliminateStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (solSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).1.toList).length = _
        rw [hnone]; simp
      have := solEliminateLength n gs (solEliminateStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (solEliminateStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [solEliminateStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [solEliminateStep]
          rw [solGetDSnocNe _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (solEliminateStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [solEliminateStep, List.length_append]
        have := solOptionLengthLe (solSimplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false))).1
        omega
      omega

private theorem SolWireStatus.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : SolWireStatus, s.Valid m → s.Valid m'
  | SolWireStatus.const _, _ => trivial
  | SolWireStatus.wire _, hj => lt_of_lt_of_le hj h

private theorem SolWireStatus.val_append (w t : List Bool) : ∀ s : SolWireStatus, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | SolWireStatus.const _, _ => rfl
  | SolWireStatus.wire _, hj => List.getD_append _ _ _ _ hj

def SolEliminationInvariant (n : ℕ) (y : List Bool) (w : List Bool) (acc : List SolWireStatus × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (SolWireStatus.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (SolWireStatus.const false)).val (solWiresFrom acc.2 y) = w.getD i false

private theorem solInvEliminate (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List SolWireStatus × List Gate), (∀ g ∈ gs, SolGateOk g) → SolEliminationInvariant n y w acc →
      SolEliminationInvariant n y (solWiresFrom gs w) (solEliminate n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (solEliminateStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := solWiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', solWiresFromLength, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (SolWireStatus.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := solSimplifySound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := solSimplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (SolWireStatus.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : solWiresFrom (acc.2 ++ r.1.toList) y = solWiresFrom r.1.toList w' := by
      rw [solWiresFromAppend]
    obtain ⟨t, ht, htl⟩ := solWiresFromPrefix r.1.toList w'
    refine ⟨by simp [solEliminateStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (SolWireStatus.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (SolWireStatus.const false)).val (solWiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [solGetDSnocEq, hl, solGetDSnocEq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [solGetDSnocNe _ _ _ _ hil, solGetDSnocNe _ _ _ _ (by omega)]
      refine ⟨SolWireStatus.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, SolWireStatus.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def solInitialStatuses (n : ℕ) (b : Bool) : List SolWireStatus :=
  List.ofFn (fun i : Fin n => SolWireStatus.wire i) ++ [SolWireStatus.const b]

private theorem solInvInitial (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    SolEliminationInvariant n (List.ofFn y) (List.ofFn y ++ [b]) (solInitialStatuses n b, []) := by
  refine ⟨by simp [solInitialStatuses], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => SolWireStatus.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [solInitialStatuses]
    rw [solGetDSnocLength _ _ _ _ l1, solGetDSnocLength _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [solInitialStatuses]
    rw [solGetDSnocNe _ _ _ _ (by omega), solGetDSnocNe _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, SolWireStatus.Valid, SolWireStatus.val, solWiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

private theorem solOfFnSnoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

private theorem solSupportNoRead (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (solSupportsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [solGateSupport L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [solGetDSnocEq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (solMemGateSupport L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [solGetDSnocNe _ _ _ _ hjl]; exact h j hj

private theorem solInputSupportsGetD (m j : ℕ) (h : j < m) :
    (solInputSupports m).getD j ∅ = {⟨j, h⟩} := by
  simp [solInputSupports, h]

private theorem solInputSupportsNoRead (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (solInputSupports (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (solInputSupports (n + 1)).getD j ∅ = {⟨j, hlt⟩} := solInputSupportsGetD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [solInputSupports]; omega)]; simp

private theorem solGateElim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map solNormalizeGate with hgs
  have hnok : ∀ g ∈ gs, SolNormalizedGateOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact solNormalizeGateOk g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (solWiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, solWiresFromNormalized, ← hev x]; rfl
  set acc := solEliminate n gs (solInitialStatuses n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      SolEliminationInvariant n (List.ofFn y) (solWiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [solOfFnSnoc]
    exact solInvEliminate n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (solInvInitial n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (SolWireStatus.const false)).val (solWiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (SolWireStatus.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (SolWireStatus.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := solEliminateLengthLt n n gs (solInitialStatuses n b, []) hnok (by simp [solInitialStatuses])
          ⟨b, solGetDSnocLength _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, solEliminateGetD n n _ gs _ (by simp [solInitialStatuses])] at hst
          have hb : (solInitialStatuses n b).getD n (SolWireStatus.const false) = SolWireStatus.const b :=
            solGetDSnocLength _ _ _ _ (by simp)
          rw [show ((solInitialStatuses n b, ([] : List Gate))).1 = solInitialStatuses n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := solSupportNoRead n gs (solInputSupports (n + 1)) hread (solInputSupportsNoRead n) C.output hout
        have hag := (solAgreeWiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (solAgreeInputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, solEliminateOk n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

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
    rw [he, hw, solGetDSnocEq, solGetDSnocEq]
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

end SolStructural

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace MajorityFloor

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with rfl | rfl | rfl
    · simp [gt, GateOp.eval]
    · simp [gt, GateOp.eval]
    · simp [gt, GateOp.eval, Nat.testBit_xor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

def majority (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

lemma majority_lower {s : ℕ} (h : HasCircuitSize 3 majority s) : 4 ≤ s := by
  have excluded : ¬ HasCircuitSize 3 majority 3 := by
    refine lower_of_search 3 8 majority [170, 204, 240] 232 3 (by decide) ?_ ?_
    · have tab : ∀ p : Fin 8,
          List.ofFn (fun i : Fin 3 => p.val.testBit i.val) =
            [170, 204, 240].map (fun t : ℕ => t.testBit p.val) ∧
          majority (fun i => p.val.testBit i.val) = (232 : ℕ).testBit p.val := by decide
      exact fun p hp => ⟨fun i => p.testBit i.val, tab ⟨p, hp⟩⟩
    · decide +kernel
  by_contra hs
  obtain ⟨C, legal, size, computes⟩ := h
  exact excluded ⟨C, legal, size.trans (by omega), computes⟩

end MajorityFloor

section Restrictions

private def posted (x : Fin 8 → Bool) : Bool :=
  ((((18446744073423220458 * 2 ^ 64 + 18446744073423220394) * 2 ^ 64 + 14757395257822316680) * 2 ^ 64 + 14757395257822316680) : ℕ).testBit
    (tableIndex x)

private def inputPosition : Fin 8 → Fin 8 := ![7, 0, 6, 5, 4, 1, 3, 2]

private def table8 (x : Fin 8 → Bool) : Bool := posted (x ∘ inputPosition)
private def table7 (x : Fin 7 → Bool) : Bool := table8 (Fin.snoc x false)
private def table6 (x : Fin 6 → Bool) : Bool := table7 (Fin.snoc x true)
private def table5 (x : Fin 5 → Bool) : Bool := table6 (Fin.snoc x false)
private def table4 (x : Fin 4 → Bool) : Bool := table5 (Fin.snoc x false)
private def table3 (x : Fin 3 → Bool) : Bool := table4 (Fin.snoc x true)

private def inputBits (n mask : ℕ) (i : Fin n) : Bool := mask.testBit i.val

private theorem restrictToSeven {s : ℕ} (h : HasCircuitSize 8 table8 (s + 1)) :
    HasCircuitSize 7 table7 s :=
  solGateElim 7 table8 false s
    ⟨inputBits 8 1, by decide +kernel⟩
    ⟨inputBits 7 0, inputBits 7 3, by decide +kernel⟩ h

private theorem restrictToSix {s : ℕ} (h : HasCircuitSize 7 table7 (s + 1)) :
    HasCircuitSize 6 table6 s :=
  solGateElim 6 table7 true s
    ⟨inputBits 7 13, by decide +kernel⟩
    ⟨inputBits 6 0, inputBits 6 3, by decide +kernel⟩ h

private theorem restrictToFive {s : ℕ} (h : HasCircuitSize 6 table6 (s + 1)) :
    HasCircuitSize 5 table5 s :=
  solGateElim 5 table6 false s
    ⟨inputBits 6 5, by decide +kernel⟩
    ⟨inputBits 5 0, inputBits 5 3, by decide +kernel⟩ h

private theorem restrictToFour {s : ℕ} (h : HasCircuitSize 5 table5 (s + 1)) :
    HasCircuitSize 4 table4 s :=
  solGateElim 4 table5 false s
    ⟨inputBits 5 5, by decide +kernel⟩
    ⟨inputBits 4 0, inputBits 4 3, by decide +kernel⟩ h

private theorem restrictToThree {s : ℕ} (h : HasCircuitSize 4 table4 (s + 1)) :
    HasCircuitSize 3 table3 s :=
  solGateElim 3 table4 true s
    ⟨inputBits 4 5, by decide +kernel⟩
    ⟨inputBits 3 0, inputBits 3 3, by decide +kernel⟩ h

private theorem table3_eq_majority : table3 = MajorityFloor.majority := by
  exact funext (by decide +kernel)

theorem numLower : ∀ t : ℕ, HasCircuitSize 8
    (fun x : Fin 8 → Bool =>
      ((((18446744073423220458 * 2 ^ 64 + 18446744073423220394) * 2 ^ 64 + 14757395257822316680) * 2 ^ 64 + 14757395257822316680) : ℕ).testBit
        (tableIndex x)) t → 9 ≤ t := by
  intro t h
  by_contra! ht
  obtain ⟨C, hC, hsize, hev⟩ := h
  have h8 : HasCircuitSize 8 table8 8 :=
    relabel_size inputPosition posted 8 ⟨C, hC, by omega, hev⟩
  have h7 := restrictToSeven (s := 7) h8
  have h6 := restrictToSix (s := 6) h7
  have h5 := restrictToFive (s := 5) h6
  have h4 := restrictToFour (s := 4) h5
  have h3 := restrictToThree (s := 3) h4
  rw [table3_eq_majority] at h3
  have hfloor := MajorityFloor.majority_lower h3
  omega

end Restrictions

end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def upperCircuit : Circuit :=
  ⟨[⟨.or,  [0, 5]⟩,
    ⟨.or,  [1, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or,  [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or,  [12, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or,  [10, 15]⟩], 16⟩

private def upperTable : ℕ :=
  ((0xFFFFFFFFEEEEEEEA * 2 ^ 64 + 0xFFFFFFFFEEEEEEAA) * 2 ^ 64 +
    0xCCCCCCCC88888888) * 2 ^ 64 + 0xCCCCCCCC88888888

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numUpper : HasCircuitSize 8 (fun x => upperTable.testBit (tableIndex x)) 9 := by
  refine ⟨upperCircuit, by simp [FanInTwo, upperCircuit], by decide, ?_⟩
  have checked : ∀ a b c d e f g h : Bool,
      let x : Fin 8 → Bool := ![a, b, c, d, e, f, g, h]
      upperCircuit.eval (List.ofFn x) = upperTable.testBit (tableIndex x) := by decide +kernel
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using checked (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

end Upper

end PEqualNP.Outside.V_meta_110483__k9

theorem PEqualNP.Outside.V_meta_110483__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => ((((18446744073423220458 * 2 ^ 64 + 18446744073423220394) * 2 ^ 64 + 14757395257822316680) * 2 ^ 64 + 14757395257822316680) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => ((((18446744073423220458 * 2 ^ 64 + 18446744073423220394) * 2 ^ 64 + 14757395257822316680) * 2 ^ 64 + 14757395257822316680) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110483__k9.Upper.numUpper, PEqualNP.Outside.V_meta_110483__k9.Lower.numLower⟩
