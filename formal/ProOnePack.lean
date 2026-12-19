import ProOneContact

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

/-- Four mutually avoiding members must block every option of a
   group outside any three named groups. -/
theorem Scene.four (a : Scene F M s G) (r m l : ι)
    (u : U ∈ F) (v : V ∈ F) (p : P ∈ F) (q : Q ∈ F)
    (x : ¬Touch U V) (y : ¬Touch U P) (z : ¬Touch U Q)
    (b : ¬Touch V P) (c : ¬Touch V Q) (d : ¬Touch P Q) :
    ∃ g ∈ s, g ≠ r ∧ g ≠ m ∧ g ≠ l ∧
      ∀ T ∈ G g, Touch U T ∨ Touch V T ∨ Touch P T ∨ Touch Q T := by
  let L : Family α := {U,V,P,Q}
  have sub : L ⊆ F := insert_subset u (insert_subset v (insert_subset p (singleton_subset_iff.mpr q)))
  have pk : Packed L := by
    refine Packed.add (Packed.add (Packed.add (by simp [Packed]) ?_) ?_) ?_
    · intro T t;rw [mem_singleton.mp t];exact fun a => d a.symm
    · intro T t
      simp only [mem_insert,mem_singleton] at t
      rcases t with rfl|rfl
      · exact fun a => b a.symm
      exact fun a => c a.symm
    intro T t
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl
    · exact fun a => x a.symm
    · exact fun a => y a.symm
    exact fun a => z a.symm
  have n {T P : Finset α} (g : ¬Touch T P) : T ≠ P := fun e => g (e ▸ self_touch T)
  have f : L.card = 4 := by simp [L,n x,n y,n z,n b,n c,n d]
  have small : ({r,m,l} : Finset ι).card < L.card := by
    rw [f]
    have := card_insert_le r ({m,l} : Finset ι)
    have := (card_le_two : ({m,l} : Finset ι).card ≤ 2)
    omega
  obtain ⟨g,i,t,k⟩ := a.toChoices.more sub pk {r,m,l} small
  simp only [mem_insert,mem_singleton,not_or] at t
  refine ⟨g,i,t.1,t.2.1,t.2.2,?_⟩
  intro T h
  obtain ⟨S,j,w⟩ := k T h
  simp only [L,mem_insert,mem_singleton] at j
  rcases j with rfl|rfl|rfl|rfl
  · exact .inl w.symm
  · exact .inr (.inl w.symm)
  · exact .inr (.inr (.inl w.symm))
  exact .inr (.inr (.inr w.symm))

theorem Witness.one_touch (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v k x y H) (d : Distinct F s G r U) :
    Touch (swapOne U i x) (swapOne V v x) ∨ Touch (swapOne U i x) (swapOne V k y) ∨
    Touch (swapOne U j y) (swapOne V v x) ∨ Touch (swapOne U j y) (swapOne V k y) := by
  by_contra! h
  have aa := mem_tips.mp a.left
  have ab := mem_tips.mp a.right
  have ba := mem_tips.mp b.left
  have bb := mem_tips.mp b.right
  obtain ⟨g,e,n,f,l,w⟩ := a.toScene.four r m l aa.2.1 ab.2.1 ba.2.1 bb.2.1
    (swap_avoid a.last a.ne aa.1 ab.1 a.xy) h.1 h.2.1 h.2.2.1 h.2.2.2
    (swap_avoid b.last b.ne ba.1 bb.1 b.xy)
  exact a.cannot b d e n f l w

end Sauer.Products.Main
