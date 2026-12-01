import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3800

private def point (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.val

private def support : Finset (Fin 6 → Bool) := {point 0, point 1, point 12}

private def coeff (p : Fin 6 → Bool) : ZMod 2 := if p ∈ support then 1 else 0

private def bit₂ (v : Bool) : ZMod 2 := if v then 1 else 0

private theorem weight : (∑ p ∈ support, coeff p) = 1 := by decide +kernel

private theorem coordinates :
    ∀ i : Fin 6, (∑ p ∈ support, coeff p * bit₂ (p i)) = bit₂ (point 13 i) := by
  decide +kernel

end PEqualNP.Outside.L_lib_3800

open PEqualNP.Outside.L_lib_3800 in
theorem PEqualNP.Outside.L_lib_3800 :
    (¬ (let rel : Finset (Fin 6 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
            ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
        let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 6 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
          @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x)
            (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
        hull 2 rel = rel)) := by
  intro h
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
  let inHull (x : Fin 6 → Bool) : Prop :=
    ∃ c : (Fin 6 → Bool) → ZMod 2,
      (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit₂ (p i)) = bit₂ (x i)
  change @Finset.filter _ inHull (fun x => Classical.propDecidable (inHull x))
    Finset.univ = rel at h
  have hs : support ⊆ rel := by
    intro p hp
    change p ∈ insert (point 0) (insert (point 1) {point 12}) at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, eq_self, iff_true] <;>
      decide +kernel
  have hz (p : Fin 6 → Bool) (hp : p ∉ support) : coeff p = 0 := by
    simp [coeff, hp]
  have hx : inHull (point 13) := by
    refine ⟨coeff, ?_, ?_⟩
    · exact (Finset.sum_subset hs (fun p _ hp => hz p hp)).symm.trans weight
    · intro i
      calc
        (∑ p ∈ rel, coeff p * bit₂ (p i)) = ∑ p ∈ support, coeff p * bit₂ (p i) :=
          (Finset.sum_subset hs (fun p _ hp => by rw [hz p hp, zero_mul])).symm
        _ = bit₂ (point 13 i) := coordinates i
  have hfiltered :
      point 13 ∈ @Finset.filter _ inHull (fun x => Classical.propDecidable (inHull x))
        Finset.univ :=
    (@Finset.mem_filter (Fin 6 → Bool) inHull (fun x => Classical.propDecidable (inHull x))
      Finset.univ (point 13)).2 ⟨Finset.mem_univ (point 13), hx⟩
  have hmem : point 13 ∈ rel := h ▸ hfiltered
  have hnot : point 13 ∉ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and, eq_self, iff_true]
    decide +kernel
  exact hnot hmem
