import ProOneBills
import ProOneCount

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

structure Bags (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (R Z : Finset ι) : Prop where
  need : ∀ r ∈ R, Need F M s G r (row G r)
  repeats : ∀ r ∈ R, ¬ SoloD F s G r
  bands : Z = R.biUnion (requests F M s G)

theorem Bags.live (d : Bags F M s G R Z) (u : l ∈ Z) : ∃ r ∈ R, Ask F M s G r l := by
  rw [d.bands] at u
  obtain ⟨r,j,p⟩ := mem_biUnion.mp u
  exact ⟨r,j,mem_requests.mp p⟩

theorem Bags.has (d : Bags F M s G R Z) (u : l ∈ Z) :
    l ∈ s ∧ (G l).card = 2 ∧ (plate G l).card = 3 ∧ (pegs G l).card = 2 := by
  obtain ⟨r,_,h⟩ := d.live u
  exact ⟨h.at_pair.1,h.at_pair.2,h.three,h.tips⟩

theorem Bags.out (d : Bags F M s G R Z) (u : r ∈ R) (a : Ask F M s G r l) :
    l ∈ Z := by
  rw [d.bands]
  exact mem_biUnion.mpr ⟨r,u,mem_requests.mpr a⟩

def trades (G : ι → Family α) (l : ι) : Family α :=
  (plate G l).image (fun i => insert i (pegs G l))

def toll (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (R Z : Finset ι) : Family α := by
  classical
  exact (Z.biUnion (trades G)).filter (fun T => ∃ r ∈ R, ∃ l, Ask F M s G r l ∧
    ∃ i ∈ label G l r, T = insert i (pegs G l))

theorem Bags.pays (d : Bags F M s G R Z) (u : r ∈ R) (a : Ask F M s G r l)
    (h : i ∈ label G l r) : insert i (pegs G l) ∈ toll F M s G R Z := by
  classical
  refine mem_filter.mpr ⟨?_,r,u,l,a,i,h,rfl⟩
  exact mem_biUnion.mpr ⟨l,d.out u a,mem_image.mpr ⟨i,(mem_inter.mp h).1,rfl⟩⟩

theorem Bags.three (d : Bags F M s G R Z) : Uniform 3 (toll F M s G R Z) := by
  classical
  intro T q
  obtain ⟨l,v,j⟩ := mem_biUnion.mp (mem_filter.mp q).1
  obtain ⟨i,k,rfl⟩ := mem_image.mp j
  rw [card_insert_of_notMem (fun a => pegs_away a k),(d.has v).2.2.2]

end Sauer.Products.Main
