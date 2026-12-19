import ProOneSizes

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
open Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M : Family α} {s : Finset ι} {G : ι → Family α}

/-- Section 10. Having at most one common point in distinct singles is
    sufficient by itself. -/
theorem Choices.sparse_singles (p : Choices F M s G) (u : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (one : ∀ r ∈ s, ∀ b ∈ s, r ≠ b → ∀ U V, G r = {U} → G b = {V} →
      (U ∩ V).card ≤ 1) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * M.card ∧ Covers F C := by
  apply p.product_all u two
  intro T t n
  exfalso
  apply n
  intro r a b z ne U V e q x y
  have h := u T t
  have f := (triple h (u _ (p.valid _ a (show U ∈ G r by rw [e];simp)))).mp x
  have g := (triple h (u _ (p.valid _ z (show V ∈ G b by rw [q];simp)))).mp y
  have w : (T ∩ U) ∪ (T ∩ V) ⊆ T := union_subset inter_subset_left inter_subset_left
  have j := card_le_card w
  have c := card_union_add_card_inter (T ∩ U) (T ∩ V)
  have k : (T ∩ U) ∩ (T ∩ V) ⊆ U ∩ V :=
    inter_subset_inter inter_subset_right inter_subset_right
  have := (card_le_card k).trans (one _ a _ z ne U V e q)
  omega

end Sauer.Products
