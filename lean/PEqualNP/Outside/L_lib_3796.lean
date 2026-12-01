import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3796 : (¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  let code (p : Fin 6 → Bool) : Nat :=
    ∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p =>
      code p ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔
        (1 : Nat) = 1)
  let bit (v : Bool) : ZMod 3 := if v then 1 else 0
  let x : Fin 6 → Bool := ![false, true, false, true, true, false]
  let c (p : Fin 6 → Bool) : ZMod 3 :=
    match code p with
    | 1 => 2
    | 9 | 18 => 1
    | _ => 0
  let InHull (x : Fin 6 → Bool) : Prop :=
    ∃ d : (Fin 6 → Bool) → ZMod 3,
      (∑ p ∈ rel, d p) = 1 ∧ ∀ i, (∑ p ∈ rel, d p * bit (p i)) = bit (x i)
  intro heq
  change @Finset.filter (Fin 6 → Bool) InHull
    (fun y => Classical.propDecidable (InHull y)) Finset.univ = rel at heq
  have hx : x ∉ rel := by decide +kernel
  have hh : InHull x := by
    refine ⟨c, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
  have hmem := (@Finset.mem_filter (Fin 6 → Bool) InHull
    (fun y => Classical.propDecidable (InHull y)) Finset.univ x).mpr
      ⟨Finset.mem_univ x, hh⟩
  exact hx (heq ▸ hmem)
