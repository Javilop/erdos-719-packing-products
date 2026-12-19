import ProOneBound

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem choices_D (a : ∀ r ∈ D, SeparateD F M s G r) :
    ∃ f : ↥D → ι, Function.Injective f ∧ ∀ i, Ask F M s G i.val (f i) := by
  classical
  have h : ∀ Q ⊆ D, Q.card ≤ (Q.biUnion (requests F M s G)).card := by
    intro Q q
    let V := Q.biUnion (requests F M s G)
    have above : ∀ i ∈ Q, 6 ≤ (V.bipartiteAbove (Ask F M s G) i).card := by
      intro i k
      refine (a i (q k)).1.1.six.trans (card_le_card ?_)
      intro l u
      rw [mem_bipartiteAbove]
      exact ⟨mem_biUnion.mpr ⟨i,k,u⟩,mem_requests.mp u⟩
    have below : ∀ l ∈ V, (Q.bipartiteBelow (Ask F M s G) l).card ≤ 6 := by
      intro l _
      apply at_most_six (F := F) (M := M) (s := s) (G := G) (l := l)
      intro i u
      rw [mem_bipartiteBelow] at u
      obtain ⟨iQ,w⟩ := u
      exact ⟨a i (q iQ),w⟩
    have u := double_bound _ _ _ _ _ above below
    change Q.card ≤ V.card
    omega
  obtain ⟨f,inj,b⟩ := select _ _ h
  exact ⟨f,inj,fun i => mem_requests.mp (b i)⟩

theorem separate_groups (d : SeparateD F M s G r) (q : SeparateR F M s G b)
    (u : Ask F M s G r l) (v : Ask F M s G b l) : False :=
  q.2 (d.1.force d.2 u v)

end Sauer.Products.Main
