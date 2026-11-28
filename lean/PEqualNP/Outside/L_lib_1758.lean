import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1758_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.CircuitMoves

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepW x := rfl

lemma foldl_stepW_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [stepW]; omega

lemma foldl_stepW_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hlt : i < (stepW w g).length := by simp [stepW]; omega
    rw [ih (stepW w g) hlt]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge_len (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

def wv (n : ℕ) (C : Circuit) (w : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma wires_len (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  rw [wires_eq_foldl, foldl_stepW_len, List.length_ofFn]

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  unfold gateAt; exact List.getD_eq_getElem C.gates _ hj

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma wv_input {n : ℕ} (C : Circuit) (w : ℕ) (hw : w < n) (x : Fin n → Bool) :
    wv n C w x = x ⟨w, hw⟩ := by
  unfold wv
  rw [wires_eq_foldl, foldl_stepW_getD_lt _ _ _ (by simp; exact hw)]
  simp [List.getD_eq_getElem?_getD, hw]

lemma wv_ge {n : ℕ} (C : Circuit) (w : ℕ) (hw : n + C.gates.length ≤ w) (x : Fin n → Bool) :
    wv n C w x = false := by
  unfold wv
  exact getD_ge_len _ _ (by rw [wires_len]; exact hw)

lemma wv_gate {n : ℕ} (C : Circuit) (j : ℕ) (hj : j < C.gates.length) (x : Fin n → Bool) :
    wv n C (n + j) x = (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i => if i < n + j then wv n C i x else false) := by
  unfold wv
  have hsplit : C.gates = C.gates.take j ++ gateAt C j :: C.gates.drop (j + 1) := by
    rw [gateAt_eq hj]
    exact (List.take_append_drop j C.gates).symm.trans (by
      congr 1; exact (List.cons_getElem_drop_succ (h := hj)).symm)
  set pre := (C.gates.take j).foldl stepW (List.ofFn x)
  have hpre_len : pre.length = n + j := by
    rw [foldl_stepW_len, List.length_ofFn, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have heq : C.wires (List.ofFn x) = (C.gates.drop (j + 1)).foldl stepW (stepW pre (gateAt C j)) := by
    rw [wires_eq_foldl]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hpre_get : ∀ i < n + j, (C.wires (List.ofFn x)).getD i false = pre.getD i false := by
    intro i hi
    rw [heq, foldl_stepW_getD_lt _ _ _ (by simp [stepW, hpre_len]; omega)]
    simp [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < pre.length by omega)]
  have hnj : (C.wires (List.ofFn x)).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => pre.getD i false) := by
    rw [heq, foldl_stepW_getD_lt _ _ _ (by simp [stepW, hpre_len])]
    simp [stepW, List.getD_eq_getElem?_getD, hpre_len]
  rw [hnj]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < n + j
  · simp only [hi, ↓reduceIte]; exact (hpre_get i hi).symm
  · simp only [hi, ↓reduceIte]; exact getD_ge_len pre i (by omega)

lemma wv_gate_rb {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ} (hj : j < C.gates.length)
    (x : Fin n → Bool) :
    wv n C (n + j) x = (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i => wv n C i x) := by
  rw [wv_gate C j hj x]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp [hRB j hj i hi]

lemma eraseGate_len (n : ℕ) (C : Circuit) (m p : ℕ) (hm : m < C.gates.length) :
    (eraseGate n C m p).gates.length = C.gates.length - 1 := by
  unfold eraseGate
  simp only [hm, ↓reduceIte, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

lemma eraseGate_gateAt_lt (n : ℕ) (C : Circuit) (m p j : ℕ) (hm : m < C.gates.length) (hj : j < m) :
    gateAt (eraseGate n C m p) j = gateAt C j := by
  unfold gateAt eraseGate
  simp only [hm, ↓reduceIte, List.getD_eq_getElem?_getD]
  have htl : j < (C.gates.take m).length := by simp; omega
  rw [List.getElem?_append_left htl, List.getElem?_take_of_lt hj]

lemma eraseGate_gateAt_ge (n : ℕ) (C : Circuit) (m p j : ℕ) (hm : m < C.gates.length)
    (hj1 : m ≤ j) (hj2 : j + 1 < C.gates.length) :
    gateAt (eraseGate n C m p) j =
      ⟨(gateAt C (j + 1)).op, (gateAt C (j + 1)).inputs.map (eraseRedirect n m p)⟩ := by
  unfold gateAt eraseGate
  simp only [hm, ↓reduceIte, List.getD_eq_getElem?_getD]
  have htl : (C.gates.take m).length = m := by simp; omega
  rw [List.getElem?_append_right (by omega), htl, List.getElem?_map, List.getElem?_drop]
  have heq : m + 1 + (j - m) = j + 1 := by omega
  rw [heq, List.getElem?_eq_getElem hj2]
  simp

lemma eraseGate_readsBack {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {m p : ℕ}
    (hm : m < C.gates.length) (hp : p < n + m) : ReadsBack n (eraseGate n C m p) := by
  have hlen := eraseGate_len n C m p hm
  intro j hj i hi
  by_cases hjm : j < m
  · rw [eraseGate_gateAt_lt n C m p j hm hjm] at hi
    exact hRB j (by omega) i hi
  · rw [eraseGate_gateAt_ge n C m p j hm (by omega) (by omega)] at hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    have hult := hRB (j + 1) (by omega) u hu
    unfold eraseRedirect
    split_ifs <;> omega

def OrC (n : ℕ) (C : Circuit) : Prop :=
  ReadsBack n C ∧ ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2

lemma orC_gateAt {n : ℕ} {C : Circuit} (h : OrC n C) {j : ℕ} (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs.length = 2 :=
  h.2 _ (gateAt_mem hj)

lemma eraseGate_orC {n : ℕ} {C : Circuit} (h : OrC n C) {m p : ℕ}
    (hm : m < C.gates.length) (hp : p < n + m) : OrC n (eraseGate n C m p) := by
  refine ⟨eraseGate_readsBack h.1 hm hp, ?_⟩
  have hlen := eraseGate_len n C m p hm
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  rw [← gateAt_eq hj]
  by_cases hjm : j < m
  · rw [eraseGate_gateAt_lt n C m p j hm hjm]
    exact orC_gateAt h (by omega)
  · rw [eraseGate_gateAt_ge n C m p j hm (by omega) (by omega)]
    have h1 := orC_gateAt h (show j + 1 < C.gates.length by omega)
    exact ⟨h1.1, by simp [h1.2]⟩

def pt {n : ℕ} (l : Fin n) : Fin n → Bool := fun h => decide (h = l)

def Sub (n : ℕ) (C : Circuit) (a b : ℕ) : Prop :=
  ∀ l : Fin n, wv n C a (pt l) = true → wv n C b (pt l) = true

lemma sub_refl (n : ℕ) (C : Circuit) (a : ℕ) : Sub n C a a := fun _ h => h

lemma sub_trans {n : ℕ} {C : Circuit} {a b c : ℕ} (h1 : Sub n C a b) (h2 : Sub n C b c) :
    Sub n C a c := fun l h => h2 l (h1 l h)

lemma or_input_sub {n : ℕ} {C : Circuit} (h : OrC n C) {j : ℕ} (hj : j < C.gates.length)
    {u : ℕ} (hu : u ∈ (gateAt C j).inputs) : Sub n C u (n + j) := by
  intro l hl
  rw [wv_gate_rb h.1 hj, (orC_gateAt h hj).1]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  exact ⟨u, hu, hl⟩

lemma erase_keep {n : ℕ} {C : Circuit} (h : OrC n C) (hn : 0 < n) {m : ℕ}
    (hm : m < C.gates.length) :
    ∀ w < n + C.gates.length, ¬ Sub n C (n + m) w → ∀ l : Fin n,
      wv n (eraseGate n C m 0) (eraseRedirect n m 0 w) (pt l) = wv n C w (pt l) := by
  have hp : (0 : ℕ) < n + m := by omega
  have hRB' := eraseGate_readsBack h.1 hm hp
  have hlen := eraseGate_len n C m 0 hm
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hns l
    by_cases hwn : w < n
    · have hred : eraseRedirect n m 0 w = w := by unfold eraseRedirect; split_ifs <;> omega
      rw [hred, wv_input _ w hwn, wv_input _ w hwn]
    · set j := w - n
      have hwj : w = n + j := by omega
      have hj : j < C.gates.length := by omega
      have hjm' : j ≠ m := by
        intro e; apply hns; rw [hwj, e]; exact sub_refl _ _ _
      by_cases hjm : j < m
      · have hred : eraseRedirect n m 0 w = n + j := by unfold eraseRedirect; split_ifs <;> omega
        rw [hred, hwj]
        have hj' : j < (eraseGate n C m 0).gates.length := by omega
        rw [wv_gate_rb hRB' hj', wv_gate_rb h.1 hj, eraseGate_gateAt_lt n C m 0 j hm hjm]
        congr 1
        apply List.map_congr_left
        intro u hu
        have hult := h.1 j hj u hu
        have hured : eraseRedirect n m 0 u = u := by unfold eraseRedirect; split_ifs <;> omega
        have hsub := or_input_sub h hj hu
        have hnu : ¬ Sub n C (n + m) u := fun hs => hns (hwj ▸ sub_trans hs hsub)
        have := ih u (by omega) (by omega) hnu l
        rwa [hured] at this
      · have hgt : m < j := by omega
        have hred : eraseRedirect n m 0 w = n + (j - 1) := by unfold eraseRedirect; split_ifs <;> omega
        rw [hred, hwj]
        have hj' : j - 1 < (eraseGate n C m 0).gates.length := by omega
        rw [wv_gate_rb hRB' hj', wv_gate_rb h.1 hj,
          eraseGate_gateAt_ge n C m 0 (j - 1) hm (by omega) (by omega)]
        have hj1 : j - 1 + 1 = j := by omega
        rw [hj1]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro u hu
        have hult := h.1 j hj u hu
        have hsub := or_input_sub h hj hu
        have hnu : ¬ Sub n C (n + m) u := fun hs => hns (hwj ▸ sub_trans hs hsub)
        exact ih u (by omega) (by omega) hnu l

def Rz (n : ℕ) (C : Circuit) (X : Finset (Fin n)) : Prop :=
  ∃ w < n + C.gates.length, ∀ l : Fin n, wv n C w (pt l) = decide (l ∈ X)

lemma rz_input {n : ℕ} (C : Circuit) (l0 : Fin n) : Rz n C {l0} := by
  refine ⟨l0.val, by omega, fun l => ?_⟩
  rw [wv_input C l0.val l0.isLt]
  unfold pt
  rcases eq_or_ne l l0 with rfl | h
  · simp
  · simp [h, Ne.symm h]

lemma rz_gate {n : ℕ} {C : Circuit} {Y : Finset (Fin n)} {w : ℕ}
    (hY : ∀ l : Fin n, wv n C w (pt l) = decide (l ∈ Y)) (h2 : 2 ≤ Y.card) : n ≤ w := by
  by_contra hlt
  push Not at hlt
  have hsub : Y ⊆ {⟨w, hlt⟩} := by
    intro l hl
    have := hY l
    rw [wv_input C w hlt] at this
    unfold pt at this
    simp only [hl, decide_true, decide_eq_true_eq] at this
    rw [Finset.mem_singleton, ← this]
  have := Finset.card_le_card hsub
  simp at this; omega

lemma sub_of_rz {n : ℕ} {C : Circuit} {g w : ℕ} {X Y : Finset (Fin n)}
    (hg : ∀ l : Fin n, wv n C g (pt l) = decide (l ∈ Y))
    (hw : ∀ l : Fin n, wv n C w (pt l) = decide (l ∈ X)) (h : Sub n C g w) : Y ⊆ X := by
  intro l hl
  have := h l (by rw [hg]; simp [hl])
  rw [hw] at this; simpa using this

lemma erase_one {n : ℕ} {C : Circuit} (h : OrC n C) {Y : Finset (Fin n)} (hY : Rz n C Y)
    (h2 : 2 ≤ Y.card) :
    ∃ C', OrC n C' ∧ C'.gates.length + 1 = C.gates.length ∧
      ∀ X, Rz n C X → ¬ Y ⊆ X → Rz n C' X := by
  obtain ⟨g, hg, hgY⟩ := hY
  have hng := rz_gate hgY h2
  have hn : 0 < n := by
    obtain ⟨l, -⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    exact l.pos
  obtain ⟨m, rfl⟩ : ∃ m, g = n + m := ⟨g - n, by omega⟩
  have hmlt : m < C.gates.length := by omega
  refine ⟨eraseGate n C m 0, eraseGate_orC h hmlt (by omega),
    by rw [eraseGate_len n C m 0 hmlt]; omega, ?_⟩
  rintro X ⟨w, hw, hwX⟩ hns
  have hnsub : ¬ Sub n C (n + m) w := fun hs => hns (sub_of_rz hgY hwX hs)
  have hwne : w ≠ n + m := by intro e; apply hnsub; rw [e]; exact sub_refl _ _ _
  refine ⟨eraseRedirect n m 0 w, ?_, fun l => ?_⟩
  · rw [eraseGate_len n C m 0 hmlt]; unfold eraseRedirect; split_ifs <;> omega
  · rw [erase_keep h hn hmlt w hw hnsub l]; exact hwX l

lemma erase_fam {n : ℕ} (Ys : Finset (Finset (Fin n))) : ∀ C : Circuit, OrC n C →
    (∀ Y ∈ Ys, Rz n C Y ∧ 2 ≤ Y.card) → (∀ Y ∈ Ys, ∀ Y' ∈ Ys, Y ≠ Y' → ¬ Y ⊆ Y') →
    ∃ C', OrC n C' ∧ C'.gates.length + Ys.card = C.gates.length ∧
      ∀ X, Rz n C X → (∀ Y ∈ Ys, ¬ Y ⊆ X) → Rz n C' X := by
  induction Ys using Finset.induction_on with
  | empty => intro C h _ _; exact ⟨C, h, by simp, fun X hX _ => hX⟩
  | insert Y Ys hYs ih =>
    intro C h hR hI
    have hY := hR Y (Finset.mem_insert_self _ _)
    obtain ⟨C1, h1, hlen1, hk1⟩ := erase_one h hY.1 hY.2
    have hR1 : ∀ Y' ∈ Ys, Rz n C1 Y' ∧ 2 ≤ Y'.card := by
      intro Y' hY'
      have hm : Y' ∈ insert Y Ys := Finset.mem_insert_of_mem hY'
      have hne : Y ≠ Y' := fun e => hYs (e ▸ hY')
      exact ⟨hk1 Y' (hR Y' hm).1 (hI Y (Finset.mem_insert_self _ _) Y' hm hne), (hR Y' hm).2⟩
    obtain ⟨C2, h2, hlen2, hk2⟩ := ih C1 h1 hR1 (fun a ha b hb hab =>
      hI a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    refine ⟨C2, h2, by rw [Finset.card_insert_of_notMem hYs]; omega, fun X hX hXs => ?_⟩
    exact hk2 X (hk1 X hX (hXs Y (Finset.mem_insert_self _ _)))
      (fun Y' hY' => hXs Y' (Finset.mem_insert_of_mem hY'))

lemma append_or {n : ℕ} {C : Circuit} (h : OrC n C) {a b : ℕ} (ha : a < n + C.gates.length)
    (hb : b < n + C.gates.length) :
    OrC n ⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ ∧
    (⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ : Circuit).gates.length = C.gates.length + 1 ∧
    (∀ w < n + C.gates.length, ∀ x : Fin n → Bool,
      wv n ⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ w x = wv n C w x) ∧
    ∀ x : Fin n → Bool, wv n ⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ (n + C.gates.length) x =
      (wv n C a x || wv n C b x) := by
  have hw : ∀ x : Fin n → Bool,
      (⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ : Circuit).wires (List.ofFn x) =
        stepW (C.wires (List.ofFn x)) ⟨GateOp.or, [a, b]⟩ := by
    intro x; rw [wires_eq_foldl, wires_eq_foldl]; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨⟨?_, ?_⟩, by simp, ?_, ?_⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < C.gates.length
    · have : gateAt (⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ : Circuit) j = gateAt C j := by
        unfold gateAt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
      rw [this] at hi; exact h.1 j hjl i hi
    · have hj' : j = C.gates.length := by omega
      subst hj'
      have : gateAt (⟨C.gates ++ [⟨GateOp.or, [a, b]⟩], C.output⟩ : Circuit) C.gates.length =
          ⟨GateOp.or, [a, b]⟩ := by
        unfold gateAt; simp
      rw [this] at hi; simp at hi; rcases hi with rfl | rfl <;> omega
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h.2 g hg
    · simp
  · intro w hwl x
    unfold wv; rw [hw x]
    simp only [stepW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [wires_len]; exact hwl)]
  · intro x
    unfold wv; rw [hw x]
    simp only [stepW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [wires_len]), wires_len]
    simp [GateOp.eval, List.getD_eq_getElem?_getD]

lemma rz_append {n : ℕ} {C : Circuit} (h : OrC n C) {A B : Finset (Fin n)} (hA : Rz n C A)
    (hB : Rz n C B) :
    ∃ C', OrC n C' ∧ C'.gates.length = C.gates.length + 1 ∧ (∀ X, Rz n C X → Rz n C' X) ∧
      Rz n C' (A ∪ B) := by
  obtain ⟨a, ha, haA⟩ := hA
  obtain ⟨b, hb, hbB⟩ := hB
  obtain ⟨hor, hlen, hold, hnew⟩ := append_or h ha hb
  refine ⟨_, hor, hlen, ?_, ?_⟩
  · rintro X ⟨w, hw, hwX⟩
    exact ⟨w, by rw [hlen]; omega, fun l => by rw [hold w hw]; exact hwX l⟩
  · refine ⟨n + C.gates.length, by rw [hlen]; omega, fun l => ?_⟩
    rw [hnew, haA, hbB]; simp [Finset.mem_union]

lemma append_fam {n : ℕ} {ι : Type*} [DecidableEq ι] (A B : ι → Finset (Fin n)) (Is : Finset ι) :
    ∀ C, OrC n C → (∀ i ∈ Is, Rz n C (A i) ∧ Rz n C (B i)) →
    ∃ C', OrC n C' ∧ C'.gates.length ≤ C.gates.length + Is.card ∧ (∀ X, Rz n C X → Rz n C' X) ∧
      ∀ i ∈ Is, Rz n C' (A i ∪ B i) := by
  induction Is using Finset.induction_on with
  | empty => intro C h _; exact ⟨C, h, by simp, fun X hX => hX, by simp⟩
  | insert i Is hi ih =>
    intro C h hR
    obtain ⟨C1, h1, hl1, hk1, hn1⟩ := ih C h (fun z hz => hR z (Finset.mem_insert_of_mem hz))
    have hi' := hR i (Finset.mem_insert_self _ _)
    obtain ⟨C2, h2, hl2, hk2, hn2⟩ := rz_append h1 (hk1 _ hi'.1) (hk1 _ hi'.2)
    refine ⟨C2, h2, by rw [Finset.card_insert_of_notMem hi]; omega, fun X hX => hk2 X (hk1 X hX), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hn2
    · exact hk2 _ (hn1 z hz)

def lit {n k : ℕ} (code : Fin n → Fin k → Bool) (i : Fin n) (J : Finset (Fin k)) :
    Finset (Fin (2*k)) :=
  Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ J, l.val = 2*j.val + (if code i j then 1 else 0))

def litOf {k : ℕ} (j : Fin k) (c : Bool) : Fin (2*k) :=
  ⟨2*j.val + (if c then 1 else 0), by have := j.isLt; split <;> omega⟩

lemma lit_eq_aux {k : ℕ} {j j' : Fin k} {c c' : Bool}
    (h : 2*j.val + (if c then 1 else 0) = 2*j'.val + (if c' then 1 else 0)) : j = j' ∧ c = c' := by
  have hj : j.val = j'.val := by split_ifs at h <;> omega
  refine ⟨Fin.ext hj, ?_⟩
  cases c <;> cases c' <;> simp at h ⊢ <;> omega

lemma mem_lit {n k : ℕ} {code : Fin n → Fin k → Bool} {i : Fin n} {J : Finset (Fin k)}
    {l : Fin (2*k)} : l ∈ lit code i J ↔ ∃ j ∈ J, l = litOf j (code i j) := by
  simp only [lit, Finset.mem_filter, Finset.mem_univ, true_and, litOf, Fin.ext_iff]

lemma litOf_mem {n k : ℕ} (code : Fin n → Fin k → Bool) (i : Fin n) (J : Finset (Fin k))
    (j : Fin k) (hj : j ∈ J) : litOf j (code i j) ∈ lit code i J :=
  mem_lit.mpr ⟨j, hj, rfl⟩

lemma litOf_inj {k : ℕ} {j j' : Fin k} {c c' : Bool} (h : litOf j c = litOf j' c') :
    j = j' ∧ c = c' := lit_eq_aux (congrArg Fin.val h)

lemma lit_sub_same {n k : ℕ} {code : Fin n → Fin k → Bool} {i : Fin n} {J J' : Finset (Fin k)}
    (h : lit code i J ⊆ lit code i J') : J ⊆ J' := by
  intro j hj
  obtain ⟨j', hj', he⟩ := mem_lit.mp (h (litOf_mem code i J j hj))
  rw [(litOf_inj he).1]; exact hj'

lemma lit_not_sub {n k : ℕ} {code : Fin n → Fin k → Bool} {i z : Fin n} {J J' : Finset (Fin k)}
    {j : Fin k} (hj : j ∈ J) (hc : code i j ≠ code z j) : ¬ lit code i J ⊆ lit code z J' := by
  intro h
  obtain ⟨j', hj', he⟩ := mem_lit.mp (h (litOf_mem code i J j hj))
  obtain ⟨e1, e2⟩ := litOf_inj he
  subst e1; exact hc e2

lemma lit_union {n k : ℕ} (code : Fin n → Fin k → Bool) (i : Fin n) (J J' : Finset (Fin k)) :
    lit code i (J ∪ J') = lit code i J ∪ lit code i J' := by
  ext l
  simp only [Finset.mem_union, mem_lit]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases hj with hj | hj
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, Or.inl hj, rfl⟩
    · exact ⟨j, Or.inr hj, rfl⟩

lemma lit_singleton {n k : ℕ} (code : Fin n → Fin k → Bool) (i : Fin n) (j0 : Fin k) :
    lit code i {j0} = {litOf j0 (code i j0)} := by
  ext l
  simp only [mem_lit, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨j0, rfl, rfl⟩

lemma lit_card {n k : ℕ} (code : Fin n → Fin k → Bool) (i : Fin n) (J : Finset (Fin k)) :
    J.card ≤ (lit code i J).card := by
  have : lit code i J = J.image (fun j => litOf j (code i j)) := by
    ext l; simp only [mem_lit, Finset.mem_image]
    constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, h.symm⟩
  rw [this, Finset.card_image_of_injective]
  intro a b hab
  exact (litOf_inj hab).1

lemma diff_of_fits {n k : ℕ} {code : Fin n → Fin k → Bool} {keep : Bool → Fin n → Finset (Fin k)}
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i z : Fin n} (hiz : i ≠ z) (b : Bool) : ∃ j ∈ keep b i, code i j ≠ code z j := by
  cases b
  · obtain ⟨j, hj, -, hc⟩ := hfits i z hiz; exact ⟨j, hj, hc⟩
  · obtain ⟨j, -, hj, hc⟩ := hfits z i (Ne.symm hiz); exact ⟨j, hj, Ne.symm hc⟩

lemma notsub_other {n k : ℕ} {code : Fin n → Fin k → Bool} {keep : Bool → Fin n → Finset (Fin k)}
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i z : Fin n} (hiz : i ≠ z) (b : Bool) (X : Finset (Fin k)) :
    ¬ lit code i (keep b i) ⊆ lit code z X := by
  obtain ⟨j, hj, hc⟩ := diff_of_fits hfits hiz b
  exact lit_not_sub hj hc

theorem fits_m {n k : ℕ} (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (S : Finset (Fin n)) (side : Fin n → Bool)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (hside : ∀ i ∈ S, ∀ z ∈ S, i ≠ z → ∃ j ∈ keep (side i) i,
      j ∈ keep (side z) z ∧ code i j ≠ code z j) :
    ∀ i z, i ≠ z → ∃ j ∈ (if i ∈ S then keep (side i) i else keep false i ∪ keep true i),
      j ∈ (if z ∈ S then keep (side z) z else keep false z ∪ keep true z) ∧ code i j ≠ code z j := by
  intro i z hiz
  by_cases hi : i ∈ S <;> by_cases hz : z ∈ S <;> simp only [hi, hz, ite_true, ite_false]
  · exact hside i hi z hz hiz
  · cases hs : side i
    · obtain ⟨j, h1, h2, hc⟩ := hfits i z hiz
      exact ⟨j, h1, Finset.mem_union_right _ h2, hc⟩
    · obtain ⟨j, h1, h2, hc⟩ := hfits z i (Ne.symm hiz)
      exact ⟨j, h2, Finset.mem_union_left _ h1, Ne.symm hc⟩
  · cases hs : side z
    · obtain ⟨j, h1, h2, hc⟩ := hfits z i (Ne.symm hiz)
      exact ⟨j, Finset.mem_union_right _ h2, h1, Ne.symm hc⟩
    · obtain ⟨j, h1, h2, hc⟩ := hfits i z hiz
      exact ⟨j, Finset.mem_union_left _ h1, h2, hc⟩
  · obtain ⟨j, h1, h2, hc⟩ := hfits i z hiz
    exact ⟨j, Finset.mem_union_left _ h1, Finset.mem_union_right _ h2, hc⟩

theorem build {n k d : ℕ} (code : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (S : Finset (Fin n)) (side : Fin n → Bool)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    (D : Circuit) (hD : D.gates.length ≤ d) (hDor : OrC (2*k) D)
    (hDT : ∀ b i, Rz (2*k) D (lit code i (keep b i)))
    (hcard : ∀ b i, 2 ≤ (keep b i).card)
    (hinc : ∀ i ∈ S, ¬ keep false i ⊆ keep true i ∧ ¬ keep true i ⊆ keep false i) :
    ∃ C, OrC (2*k) C ∧
      C.gates.length + S.card ≤ d + (Finset.univ.filter (fun i : Fin n => i ∉ S ∧
        2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card)).card ∧
      ∀ i, Rz (2*k) C (lit code i
        (if i ∈ S then keep (side i) i else keep false i ∪ keep true i)) := by
  set H := Finset.univ.filter (fun i : Fin n => i ∉ S ∧
    2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card) with hH
  set E := Finset.univ.filter (fun i : Fin n => i ∉ S ∧ i ∉ H ∧
    ¬ keep false i ⊆ keep true i ∧ ¬ keep true i ⊆ keep false i) with hE
  let eb : Fin n → Bool := fun i => if (keep false i \ keep true i).card < 2 then false else true
  let dside : Fin n → Bool := fun i => if i ∈ S then !(side i) else eb i
  let dset : Fin n → Finset (Fin (2*k)) := fun i => lit code i (keep (dside i) i)

  have hEone : ∀ i ∈ E, ∃ j0, keep (eb i) i \ keep (!eb i) i = {j0} := by
    intro i hi
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hiS, hiH, h01, h10⟩ := hi
    have hnh : ¬ (2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card) := by
      intro hh; apply hiH; simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hiS, hh⟩
    by_cases hc : (keep false i \ keep true i).card < 2
    · have heb : eb i = false := by simp only [eb, hc, ite_true]
      rw [heb]
      apply Finset.card_eq_one.mp
      have := (Finset.sdiff_nonempty.mpr h01).card_pos
      simp only [Bool.not_false]; omega
    · have heb : eb i = true := by simp only [eb, hc, ite_false]
      rw [heb]
      apply Finset.card_eq_one.mp
      have := (Finset.sdiff_nonempty.mpr h10).card_pos
      simp only [Bool.not_true]; omega
  have hES : ∀ i ∈ E, i ∉ S := by
    intro i hi; simp only [hE, Finset.mem_filter] at hi; exact hi.2.1
  have hEH : ∀ i ∈ E, i ∉ H := by
    intro i hi; simp only [hE, Finset.mem_filter] at hi; exact hi.2.2.1
  have hHS : ∀ i ∈ H, i ∉ S := by
    intro i hi; simp only [hH, Finset.mem_filter] at hi; exact hi.2.1

  have hown : ∀ i ∈ S ∪ E, ¬ keep (dside i) i ⊆ keep (!dside i) i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have hd : dside i = !(side i) := by simp only [dside, hi, ite_true]
      rw [hd, Bool.not_not]
      cases side i
      · exact (hinc i hi).2
      · exact (hinc i hi).1
    · have hd : dside i = eb i := by simp only [dside, hES i hi, ite_false]
      rw [hd]
      obtain ⟨j0, hj0⟩ := hEone i hi
      intro hsub
      have : j0 ∈ keep (eb i) i \ keep (!eb i) i := by rw [hj0]; exact Finset.mem_singleton_self _
      rw [Finset.mem_sdiff] at this
      exact this.2 (hsub this.1)
  set Ys := (S ∪ E).image dset with hYs
  have hinj : Set.InjOn dset ↑(S ∪ E) := by
    intro i _ z _ he
    by_contra hiz
    exact notsub_other hfits hiz (dside i) (keep (dside z) z) (le_of_eq he)
  have hYcard : Ys.card = S.card + E.card := by
    rw [hYs, Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]; intro i hiS hiE; exact hES i hiE hiS
  have hYR : ∀ Y ∈ Ys, Rz (2*k) D Y ∧ 2 ≤ Y.card := by
    intro Y hY
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hY
    exact ⟨hDT _ _, le_trans (hcard _ _) (lit_card _ _ _)⟩
  have hYI : ∀ Y ∈ Ys, ∀ Y' ∈ Ys, Y ≠ Y' → ¬ Y ⊆ Y' := by
    intro Y hY Y' hY' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hY'
    have hiz : i ≠ z := by rintro rfl; exact hne rfl
    exact notsub_other hfits hiz _ _
  obtain ⟨C1, h1, hl1, hk1⟩ := erase_fam Ys D hDor hYR hYI
  have surv : ∀ i b, (i ∈ S ∪ E → b ≠ dside i) → Rz (2*k) C1 (lit code i (keep b i)) := by
    intro i b hb
    apply hk1 _ (hDT b i)
    intro Y hY
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hY
    by_cases hzi : z = i
    · subst hzi
      have hb' := hb hz
      have key : ∀ x y : Bool, x ≠ y → x = !y := by decide
      rw [key b (dside z) hb']
      intro hsub
      exact hown z hz (lit_sub_same hsub)
    · exact notsub_other hfits hzi _ _
  let A : Fin n → Finset (Fin (2*k)) := fun i =>
    if i ∈ H then lit code i (keep false i) else lit code i (keep (!eb i) i)
  let B : Fin n → Finset (Fin (2*k)) := fun i =>
    if i ∈ H then lit code i (keep true i) else lit code i (keep (eb i) i \ keep (!eb i) i)
  have hAB : ∀ i ∈ H ∪ E, Rz (2*k) C1 (A i) ∧ Rz (2*k) C1 (B i) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have hnot : i ∉ S ∪ E := by
        rw [Finset.mem_union]; rintro (h | h)
        · exact hHS i hi h
        · exact hEH i h hi
      simp only [A, B, hi, ite_true]
      exact ⟨surv i false (fun h => absurd h hnot), surv i true (fun h => absurd h hnot)⟩
    · have hiH := hEH i hi
      simp only [A, B, hiH, ite_false]
      refine ⟨surv i (!eb i) (fun _ => ?_), ?_⟩
      · have hd : dside i = eb i := by simp only [dside, hES i hi, ite_false]
        rw [hd]; cases eb i <;> simp
      · obtain ⟨j0, hj0⟩ := hEone i hi
        rw [hj0, lit_singleton]
        exact rz_input _ _
  obtain ⟨C2, h2, hl2, hk2, hn2⟩ := append_fam A B (H ∪ E) C1 h1 hAB
  refine ⟨C2, h2, ?_, ?_⟩
  · have hu := Finset.card_union_le H E
    omega
  · intro i
    by_cases hiS : i ∈ S
    · simp only [hiS, ite_true]
      apply hk2
      apply surv
      intro _
      simp only [dside, hiS, ite_true]
      cases side i <;> simp
    · simp only [hiS, ite_false]
      by_cases hiHE : i ∈ H ∪ E
      · have := hn2 i hiHE
        convert this using 2
        rcases Finset.mem_union.mp hiHE with hi | hi
        · simp only [A, B, hi, ite_true]; exact lit_union _ _ _ _
        · simp only [A, B, hEH i hi, ite_false]
          rw [← lit_union, Finset.union_sdiff_self_eq_union]
          cases eb i
          · simp [Finset.union_comm]
          · simp
      · have hnE : i ∉ E := fun h => hiHE (Finset.mem_union_right _ h)
        have hnH : i ∉ H := fun h => hiHE (Finset.mem_union_left _ h)
        have hnest : keep false i ⊆ keep true i ∨ keep true i ⊆ keep false i := by
          by_contra hc
          push Not at hc
          apply hnE
          simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hiS, hnH, hc.1, hc.2⟩
        have hnot : i ∈ S ∪ E → False := by
          rw [Finset.mem_union]; rintro (h | h)
          · exact hiS h
          · exact hnE h
        rcases hnest with hn | hn
        · rw [Finset.union_eq_right.mpr hn]
          exact hk2 _ (surv i true (fun h => (hnot h).elim))
        · rw [Finset.union_eq_left.mpr hn]
          exact hk2 _ (surv i false (fun h => (hnot h).elim))
end PEqualNP.Outside.L_lib_1758_aux

open PEqualNP.Outside.L_lib_1758_aux

theorem PEqualNP.Outside.L_lib_1758 : (let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ k n d : Nat, ∀ code : Fin n → Fin k → Bool,
  let bank := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    Finset.univ.image (fun entry : Bool × Fin n =>
      Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
        l.val = 2*j.val + (if code entry.2 j then 1 else 0)))
  let fits := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j
  ∀ (keep : Bool → Fin n → Finset (Fin k)) (S : Finset (Fin n)) (side : Fin n → Bool),
    fits keep → decoder k d (bank keep) →
    (∀ b i, 2 ≤ (keep b i).card) →
    (∀ i ∈ S, ¬ keep false i ⊆ keep true i ∧ ¬ keep true i ⊆ keep false i) →
    (∀ i ∈ S, ∀ z ∈ S, i ≠ z → ∃ j ∈ keep (side i) i,
      j ∈ keep (side z) z ∧ code i j ≠ code z j) →
    let hard := Finset.univ.filter (fun i : Fin n => i ∉ S ∧
      2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card)
    let m := fun i => if i ∈ S then keep (side i) i else keep false i ∪ keep true i
    fits (fun _ => m) ∧ ∃ e : Nat, decoder k e (bank (fun _ => m)) ∧ e + S.card ≤ d + hard.card) := by
  intro decoder k n d code bank fits keep S side hfits hdec hcard hinc hside hard m
  obtain ⟨D, hD, hRB, hgates, hT⟩ := hdec
  have hDT : ∀ b i, Rz (2*k) D (lit code i (keep b i)) := by
    intro b i
    exact hT _ (Finset.mem_image.mpr ⟨(b, i), Finset.mem_univ _, rfl⟩)
  obtain ⟨C, hC, hlen, hCT⟩ := build code keep S side hfits D hD ⟨hRB, hgates⟩ hDT hcard hinc
  refine ⟨fits_m code keep S side hfits hside, C.gates.length, ⟨C, le_refl _, hC.1, hC.2, ?_⟩, hlen⟩
  intro T hTm
  obtain ⟨⟨b, i⟩, -, rfl⟩ := Finset.mem_image.mp hTm
  exact hCT i
