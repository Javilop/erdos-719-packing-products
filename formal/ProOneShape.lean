import ProOneWatch

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Need.shape (a : Need F M s G r U) (l : i ∈ U) (m : j ∈ U) (n : i ≠ j) :
    (∃ g x y H, Witness F M s G r U g i j x y H) ∨ ∃ g h, Crooked F M s G r U g i j h := by
  obtain ⟨x,hx,y,hy,d⟩ := a.choose l m n
  obtain ⟨u,N,v⟩ := mem_tips.mp hx
  obtain ⟨w,L,r⟩ := mem_tips.mp hy
  obtain ⟨g,b,c,P,p,Q,q,z,o,t,e,f⟩ := a.toChoices.witness N L
    (swap_avoid m n u w d) v r
  have P4 := a.size4 _ (a.valid _ b p)
  have Q4 := a.size4 _ (a.valid _ b q)
  have two : G g = {P,Q} :=
    (eq_of_subset_of_card_le (insert_subset p (singleton_subset_iff.mpr q))
      (by rw [card_pair z];exact a.two _ b)).symm
  have cost : (G g).card = 2 := by rw [two,card_pair z]
  have op := a.separate _ a.index _ b c.symm _ a.atG _ p
  have oq := a.separate _ a.index _ b c.symm _ a.atG _ q
  obtain ⟨H,j3,X,A,Y,B,rfl,rfl⟩ := det_ends P4 Q4 (a.toChoices.one_position p q b)
  have key := mem_blockKeys (U := U) z two
  rw [key_of_witness j3 A B a.sizeU l m n u w d op oq o e t f] at key
  rcases forms j3 A B a.sizeU l m n u w d op oq o e t f with
    ⟨rfl,rfl,h⟩|⟨rfl,rfl,a₀,b₀,rfl⟩
  · exact .inl ⟨g,X,Y,H,⟨a,b,cost,l,m,n,key,hx,hy,d,a.clasp l m hx hy d⟩,j3,h,A,B,two⟩
  right
  refine ⟨g,a₀,a,b,l,m,n,key,b₀,?_⟩
  intro t o v k
  have eq := a.clasp l m hx hy d t o
  have h : insert v {a₀,x,y} ∈ G g := by
    rw [two]
    rcases mem_insert.mp k with rfl|e
    · exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_singleton.mp e]
    exact mem_insert_self _ _
  refine ⟨_,h,?_⟩
  intro u w
  simp only [mem_insert,mem_singleton] at w ⊢
  grind

end Sauer.Products.Main
