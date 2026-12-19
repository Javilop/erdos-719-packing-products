import ProOneSetup

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main


open Classical in
theorem double_bound {κ ν : Type*} (A : Finset κ) (B : Finset ν)
    (link : κ → ν → Prop) [∀ i j, Decidable (link i j)] (a b : ℕ)
    (lo : ∀ i ∈ A, a ≤ (B.bipartiteAbove link i).card)
    (hi : ∀ j ∈ B, (A.bipartiteBelow link j).card ≤ b) :
    A.card * a ≤ B.card * b := by
  have x : ∑ _ ∈ A, a ≤ ∑ i ∈ A, (B.bipartiteAbove link i).card :=
    sum_le_sum lo
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow link] at x
  have y : ∑ j ∈ B, (A.bipartiteBelow link j).card ≤ ∑ _ ∈ B, b :=
    sum_le_sum hi
  simpa using x.trans y

open Classical in
theorem capacity {κ ν : Type*} [DecidableEq ν] (A : Finset κ) (B : Finset ν)
    (f : κ → ν) (b : ℕ) (g : ∀ i ∈ A, f i ∈ B)
    (cap : ∀ j ∈ B, (A.filter (fun i => f i = j)).card ≤ b) :
    A.card ≤ B.card * b := by
  have p := double_bound A B (fun i j => f i = j) 1 b
    (fun i h => card_pos.mpr ⟨f i,by rw [mem_bipartiteAbove];exact ⟨g i h,rfl⟩⟩)
    (fun j h => by
      have h' : A.bipartiteBelow (fun i j => f i = j) j =
          A.filter (fun i => f i = j) := by ext k;rw [mem_bipartiteBelow,mem_filter]
      rw [h'];exact cap j h)
  simpa using p

theorem select {κ ν : Type*} [DecidableEq ν] (A : Finset κ) (E : κ → Finset ν)
    (bound : ∀ Q ⊆ A, Q.card ≤ (Q.biUnion E).card) :
    ∃ f : ↥A → ν, Function.Injective f ∧ ∀ i, f i ∈ E i.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥A => E i.val)).mp
  intro s
  have a : s.image Subtype.val ⊆ A := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.property
  have b := bound _ a
  rw [card_image_of_injective _ Subtype.val_injective] at b
  refine b.trans (card_le_card ?_)
  intro x h
  obtain ⟨z,k,w⟩ := mem_biUnion.mp h
  obtain ⟨i,j,rfl⟩ := mem_image.mp k
  exact mem_biUnion.mpr ⟨_,j,w⟩

end Sauer.Products.Main
