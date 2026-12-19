import ProOneAsk

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Need.for_pair (d : Need F M s G r (row G r)) (f : B ∈ powersetCard 2 (row G r)) :
    ∃ l, Ask F M s G r l ∧ label G l r = B := by
  obtain ⟨le,t⟩ := mem_powersetCard.mp f
  have n : (row G r \ B).card = 2 := by rw [card_sdiff_of_subset le,d.sizeU,t]
  obtain ⟨i,j,z,eq⟩ := card_eq_two.mp n
  have iU : i ∈ row G r \ B := by rw [eq];simp
  have jU : j ∈ row G r \ B := by rw [eq];simp
  obtain ⟨l,x,y,H,a⟩ := d.watch (mem_sdiff.mp iU).1 (mem_sdiff.mp jU).1 z
  refine ⟨l,⟨_,_,_,_,_,a⟩,?_⟩
  rw [label,a.core]
  ext u
  have e : u ∈ row G r \ B ↔ u ∈ ({i,j} : Finset α) := by rw [eq]
  simp only [mem_sdiff,mem_insert,mem_singleton] at e
  simp only [mem_erase]
  specialize @le u
  grind

theorem Need.six (d : Need F M s G r (row G r)) : 6 ≤ (requests F M s G r).card := by
  have z : powersetCard 2 (row G r) ⊆ (requests F M s G r).image (fun l => label G l r) := by
    intro B f
    obtain ⟨l,k,e⟩ := d.for_pair f
    exact mem_image.mpr ⟨l,mem_requests.mpr k,e⟩
  have v := (card_le_card z).trans card_image_le
  rw [card_powersetCard,d.sizeU] at v
  exact v

end Sauer.Products.Main
