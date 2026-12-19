import ProOneLiteral

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Scene.charge_singles (d : Scene F M s G)
    (e : ∀ r, Need F M s G r (row G r) → Assisted F M s G C r) :
    ∃ B : Family α, Uniform 3 B ∧ B.card ≤ 3 * (s \ pairs s G).card ∧
      ∀ T ∈ F, ¬ WholePair s G T → AtMostOneSingle s G T → Paid (C ∪ B) T := by
  obtain ⟨B,u,c,p⟩ := collect (s \ pairs s G)
    (fun r X => ∀ T ∈ F, Local s G r T → Touch (row G r) T → Paid (C ∪ X) T)
    (fun r h => (d.regular (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).clean (e r))
  refine ⟨B,u,c,?_⟩
  intro T k n h
  obtain ⟨r,j,v,t⟩ := d.unique_contact k n h
  obtain ⟨X,x,z⟩ := p r j
  exact (z T k v t).mono (union_subset_union (Subset.refl _) x)

end Sauer.Products.Main

namespace Sauer.Products
open Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M : Family α} {s : Finset ι} {G : ι → Family α}

/-- Theorem 1 for arbitrary numbers of singleton and paired positions. -/
theorem Choices.product_cover (h : Choices F M s G) (u : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * M.card ∧
      ∀ T ∈ F, WholePair s G T ∨ AtMostOneSingle s G T → Paid C T := by
  have d : Scene F M s G := ⟨h,u,two⟩
  obtain ⟨C,c,k,b,e⟩ := d.charge_pairs
  obtain ⟨B,g,v,f⟩ := d.charge_singles e
  refine ⟨C ∪ B,union_uniform c g,?_,?_⟩
  · have := card_union_le C B
    have := card_sdiff_add_card_eq_card (show pairs s G ⊆ s from filter_subset _ _)
    rw [h.size]
    omega
  intro T t p
  by_cases z : WholePair s G T
  · exact (z.charge b).mono subset_union_left
  exact f T t z (p.resolve_left z)

/-- The full-cover condition of Theorem 1. -/
theorem Choices.product_all (h : Choices F M s G) (u : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (test : ∀ T ∈ F, ¬ AtMostOneSingle s G T → WholePair s G T) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 * M.card ∧ Covers F C := by
  obtain ⟨C,c,k,p⟩ := h.product_cover u two
  refine ⟨C,c,k,?_⟩
  intro T t
  exact p T t (or_iff_not_imp_right.mpr (test T t))

end Sauer.Products
