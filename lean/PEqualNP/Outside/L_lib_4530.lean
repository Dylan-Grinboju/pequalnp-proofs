import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4530 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro heq
  let point (n : Nat) : Fin 4 → Bool := fun i => n.testBit i.val
  rw [Finset.ext_iff] at heq
  specialize heq (point 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heq
  have excluded : ¬ ((∑ i : Fin 4, if point 1 i = true then 2 ^ (i : Nat) else 0 : Nat)
      ∈ ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1) := by
    decide +kernel
  apply excluded
  apply heq.mpr

  refine ⟨fun p => if p = point 0 ∨ p = point 2 ∨ p = point 3 then 1 else 0, ?_, ?_⟩
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
