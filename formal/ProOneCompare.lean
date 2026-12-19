import ProOneSix
import ProOneConflict

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

theorem Ask.dispute (a : Ask F M s G r l) (b' : Ask F M s G b l)
    (d : SoloD F s G r) (n : label G l r ≠ label G l b) :
    SoloD F s G b ∧ ((row G r \ plate G l) ∩ (row G b \ plate G l)).Nonempty := by
  obtain ⟨i,j,x,y,H,a⟩ := a
  obtain ⟨v,k,w,t,O,u⟩ := b'
  have e := a.gate.points.symm.trans u.gate.points
  have g := a.gate.core.symm.trans u.gate.core
  subst O
  have c := a.xy
  have z := u.xy
  have x' : x ∈ ({w,t} : Finset α) := by rw [← e];simp
  have y' : y ∈ ({w,t} : Finset α) := by rw [← e];simp
  simp only [mem_insert,mem_singleton] at x' y'
  have f : (x = w ∧ y = t) ∨ (x = t ∧ y = w) := by grind
  rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact a.dispute u d n
  exact a.dispute u.swap d n

theorem Pending.force (a : Pending F M s G r) (d : SoloD F s G r)
    (l1 : Ask F M s G r l) (l2 : Ask F M s G b l) : SoloD F s G b := by
  by_cases n : label G l r = label G l b
  · obtain ⟨m,e,t⟩ := a.2 l l1
    have h := (l1.dispute e d t).1
    exact (e.dispute l2 h (by rw [← n];exact Ne.symm t)).1
  exact (l1.dispute l2 d n).1

omit [DecidableEq ι] in
theorem Ask.same (a : Ask F M s G r l) (b' : Ask F M s G b l)
    (e : label G l r = label G l b) (h1 : i ∈ row G r \ plate G l)
    (h2 : i ∈ row G b \ plate G l) : r = b := by
  have u : i ∉ label G l r := fun f => (mem_sdiff.mp h1).2 (mem_inter.mp f).1
  refine a.need.share a.need.index b'.need.index a.need.atG b'.need.atG
    (B := insert i (label G l r)) (by rw [card_insert_of_notMem u,a.size]) ?_ ?_
  · exact insert_subset (mem_sdiff.mp h1).1 inter_subset_right
  rw [e]
  exact insert_subset (mem_sdiff.mp h2).1 inter_subset_right

end Sauer.Products.Main
