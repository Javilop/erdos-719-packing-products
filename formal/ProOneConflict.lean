import ProOneMeet

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Witness.across (a : Witness F M s G r U l i j x y H) (u : h ∈ tag G l U) :
    ∃ g z w t A, Witness F M s G r U g i z w t A ∧ g ≠ l ∧
      Contains G g {x,h,j} := by
  obtain ⟨z,f,n,r,q⟩ := a.next_tag u
  obtain ⟨g,w,t,A,b⟩ := a.toNeed.watch a.first f n
  have v := u
  rw [a.core] at v
  obtain ⟨c,m⟩ := mem_erase.mp v
  refine ⟨g,z,w,t,A,b,?_,b.through a.left (insert_subset (mem_erase.mpr ⟨q.symm,m⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨r.symm,mem_erase.mpr ⟨a.ne.symm,a.last⟩⟩)))⟩
  intro x
  subst g
  have h : j ∈ ({i,z} : Finset α) := (a.agree b) ▸ (mem_insert_of_mem (mem_singleton_self j))
  exact r (mem_singleton.mp ((mem_insert.mp h).resolve_left a.ne.symm)).symm

theorem Witness.not_mixed (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v j x y H)
    (d : Distinct F s G r U) : Distinct F s G m V := by
  obtain ⟨h,u,t⟩ := a.shared b
  obtain ⟨g,_,_,_,_,q,ne,X,p,p'⟩ := a.across u
  obtain ⟨g',_,_,_,_,w,_,Y,f,f'⟩ := b.across t
  have K : h ∈ H := a.gate.core ▸ (mem_inter.mp u).1
  have z : ({x,h,j} : Finset α).card = 3 :=
    card_eq_three.mpr ⟨x,h,j,fun v => a.xout (v.symm ▸ K),
      fun v => (mem_tips.mp a.left).1 (v.symm ▸ a.last),fun v => a.swap.outside (v ▸ K),rfl⟩
  have eq := a.toScene.share q.active w.active p f z p' f'
  subst g'
  rcases b.toNeed.classify with z|⟨_,_,z⟩
  · exact z
  exact (ne (a.distinguish d q ((b.all_pegs z).trans (w.all_pegs z).symm)).symm).elim

theorem Witness.dispute (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v k x y H) (d : Distinct F s G r U)
    (n : tag G l U ≠ tag G l V) :
    Distinct F s G m V ∧ ((U \ plate G l) ∩ (V \ plate G l)).Nonempty := by
  rcases a.one_touch b d with h|h|h|h
  · obtain ⟨f,_⟩ := a.aligned b n h
    subst k
    rw [a.gate.core]
    exact ⟨a.not_mixed b d,j,mem_inter.mpr ⟨mem_sdiff.mpr ⟨a.last,a.swap.outside⟩,
      mem_sdiff.mpr ⟨b.last,b.swap.outside⟩⟩⟩
  · exact (a.xy (a.aligned b.swap n h).2).elim
  · exact (a.xy.symm (a.swap.aligned b n h).2).elim
  obtain ⟨f,_⟩ := a.swap.aligned b.swap n h
  subst v
  rw [a.gate.core]
  exact ⟨a.swap.not_mixed b.swap d,i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨a.first,a.outside⟩,
    mem_sdiff.mpr ⟨b.first,b.outside⟩⟩⟩

end Sauer.Products.Main
