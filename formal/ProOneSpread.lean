import ProOneSetup

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

omit [DecidableEq ι] in
theorem enough (u : U.card = 4) (m : k ∈ U) (n : v ∈ U) (z : k ≠ v) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ k ∧ a ≠ v ∧ b ≠ k ∧ b ≠ v ∧ a ≠ b := by
  obtain ⟨a,h,b,f,d⟩ := one_lt_card.mp
    (by rw [card_complement_pair u m n z];decide : 1 < ((U.erase k).erase v).card)
  obtain ⟨e,g⟩ := mem_erase.mp h
  obtain ⟨j,o⟩ := mem_erase.mp g
  obtain ⟨w,p⟩ := mem_erase.mp f
  obtain ⟨q,y⟩ := mem_erase.mp p
  exact ⟨a,o,b,y,j,e,q,w,d⟩

theorem Need.spread (a : Need F M s G r U) (iU : i ∈ U) (w0 : w ∈ tips F s G r U i)
    (many : ∀ j ∈ U, i ≠ j → ∃ t ∈ tips F s G r U j, w ≠ t)
    (jU : j ∈ U) (n : i ≠ j) (x0 : x ∈ tips F s G r U j)
    (y0 : y ∈ tips F s G r U j) (h : w ≠ x) (t : w ≠ y) : x = y := by
  obtain ⟨b,bU,c,cU,bi,bj,ci,cj,bc⟩ := enough a.sizeU iU jU n
  obtain ⟨u,u0,wu⟩ := many _ bU bi.symm
  obtain ⟨v,v0,wv⟩ := many _ cU ci.symm
  have z := mem_tips.mp w0
  let S : Finset (α × α) := {(j,x),(j,y),(b,u),(c,v)}
  have s := a.toChoices.list_bound a.size4 a.two a.index a.single iU z.1 z.2.1 z.2.2 S
  have q : S.card ≤ 3 := by
    refine s ?_
    intro e m
    simp only [S,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨jU,(mem_tips.mp x0).1,n,h,(mem_tips.mp x0).2⟩
    · exact ⟨jU,(mem_tips.mp y0).1,n,t,(mem_tips.mp y0).2⟩
    · exact ⟨bU,(mem_tips.mp u0).1,bi.symm,wu,(mem_tips.mp u0).2⟩
    exact ⟨cU,(mem_tips.mp v0).1,ci.symm,wv,(mem_tips.mp v0).2⟩
  by_contra xny
  simp [S,bj.symm,cj.symm,bc,xny] at q

end Sauer.Products.Main
