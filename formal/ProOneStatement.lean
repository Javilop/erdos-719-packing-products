import ProOneSizes
import ProOneLinks

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
open Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Theorem 1 with all the hypotheses and targets written in cardinalities.
    The number of groups bounds every packing. Choosing a member of each
    group attains it. Touching within a paired group follows automatically. -/
theorem products_literal (F : Finset (Finset α))
    (s : Finset ι) (G : ι → Finset (Finset α))
    (four : ∀ T ∈ F, T.card = 4)
    (size : ∀ i ∈ s, 1 ≤ (G i).card ∧ (G i).card ≤ 2)
    (inside : ∀ i ∈ s, G i ⊆ F)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ P ∈ G i, ∀ Q ∈ G j, (P ∩ Q).card ≤ 2)
    (maximum : ∀ L ⊆ F, (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 2) →
      L.card ≤ s.card) :
    ∃ C : Finset (Finset α), (∀ A ∈ C, A.card = 3) ∧ C.card ≤ 3 * s.card ∧
      ∀ T ∈ F, ((∃ i ∈ s, (G i).card = 2 ∧ ∀ P ∈ G i, 3 ≤ (T ∩ P).card) ∨
        (s.filter (fun i => (G i).card = 1 ∧ ∀ P ∈ G i, 3 ≤ (T ∩ P).card)).card ≤ 1) →
          ∃ A ∈ C, A ⊆ T := by
  obtain ⟨M,h⟩ := packing_size four (fun i u => card_pos.mp (size i u).1)
    inside apart maximum
  obtain ⟨C,c,k,p⟩ := h.product_cover four (fun i u => (size i u).2)
  rw [h.size] at k
  refine ⟨C,c,k,?_⟩
  intro T t v
  have n : ∀ r ∈ s, ∀ P ∈ G r, P.card = 4 := fun _ j _ q => four _ (inside _ j q)
  exact p T t (v.imp (both (four _ t) n) (few_singles (four _ t) n))

end Sauer.Products
