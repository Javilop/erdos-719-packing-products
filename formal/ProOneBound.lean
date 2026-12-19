import ProOneCompare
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

def SeparateD (F M : Family α) (s : Finset ι) (G : ι → Family α) (r : ι) : Prop :=
  Pending F M s G r ∧ SoloD F s G r

def SeparateR (F M : Family α) (s : Finset ι) (G : ι → Family α) (r : ι) : Prop :=
  Pending F M s G r ∧ ¬ SoloD F s G r

theorem same_pair (op : Ask F M s G m l)
    (all : ∀ r ∈ D, Ask F M s G r l ∧ SoloD F s G r ∧ label G l r = B)
    (diff : B ≠ label G l m) : D.card ≤ 2 := by
  classical
  have pick : ∀ r : ↥D, ∃ i, i ∈ row G r \ plate G l ∧ i ∈ row G m \ plate G l := by
    intro r
    obtain ⟨a,d,e⟩ := all _ r.property
    obtain ⟨i,f⟩ := (a.dispute op d (by rw [e];exact diff)).2
    exact ⟨i,mem_inter.mp f⟩
  choose g h using pick
  have inj : Function.Injective g := by
    intro i j ij
    obtain ⟨a,_,e⟩ := all _ i.property
    obtain ⟨b,_,z⟩ := all _ j.property
    exact Subtype.ext (a.same b (e.trans z.symm) (h i).1 (ij.symm ▸ (h j).1))
  have u : (univ.image g) ⊆ row G m \ plate G l := by
    intro i e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact (h j).2
  have := card_le_card u
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,op.compl] at this
  exact this

theorem at_most_six (all : ∀ r ∈ D, SeparateD F M s G r ∧ Ask F M s G r l) :
    D.card ≤ 6 := by
  classical
  by_cases z : D.Nonempty
  · obtain ⟨r,k⟩ := z
    have q := (all _ k).2
    have h := capacity D (powersetCard 2 (plate G l)) (label G l) 2
      (fun r u => mem_powersetCard.mpr ⟨inter_subset_left,(all _ u).2.size⟩) (by
        intro B _
        by_cases f : (D.filter (fun r => label G l r = B)).Nonempty
        · obtain ⟨i,g⟩ := f
          obtain ⟨p,e⟩ := mem_filter.mp g
          obtain ⟨a,v⟩ := all _ p
          obtain ⟨m,o,y⟩ := a.1.2 l v
          refine same_pair o ?_ (B := B) (by rw [← e];exact y)
          intro b b'
          obtain ⟨bD,bB⟩ := mem_filter.mp b'
          exact ⟨(all _ bD).2,(all _ bD).1.2,bB⟩
        rw [not_nonempty_iff_eq_empty.mp f];simp)
    rw [card_powersetCard,q.three] at h
    exact h
  rw [not_nonempty_iff_eq_empty.mp z];simp

end Sauer.Products.Main
