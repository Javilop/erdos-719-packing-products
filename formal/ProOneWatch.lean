import ProOneTypes

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

structure ChoiceAt (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) (l : ι) (i j x y : α) : Prop
    extends Need F M s G r U where
  active : l ∈ s
  pair : (G l).card = 2
  first : i ∈ U
  last : j ∈ U
  ne : i ≠ j
  key : ({i,j} : Finset α) ∈ blockKeys U (G l)
  left : x ∈ tips F s G r U i
  right : y ∈ tips F s G r U j
  xy : x ≠ y
  values : ∀ a ∈ tips F s G r U i ∪ tips F s G r U j, a = x ∨ a = y

structure Witness (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) (l : ι) (i j x y : α) (H : Finset α) : Prop
    extends ChoiceAt F M s G r U l i j x y where
  triple : H.card = 3
  footprint : H ∩ U = (U.erase i).erase j
  xout : x ∉ H
  yout : y ∉ H
  ends : G l = {insert x H,insert y H}

def Contains (G : ι → Family α) (l : ι) (B : Finset α) : Prop :=
  ∃ P ∈ G l, B ⊆ P

/-- Only the incidences used in the parity obstruction to form B. -/
structure Crooked (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) (l : ι) (i j h : α) : Prop
    extends Need F M s G r U where
  active : l ∈ s
  first : i ∈ U
  last : j ∈ U
  ne : i ≠ j
  key : ({i,j} : Finset α) ∈ blockKeys U (G l)
  center : h ∈ (U.erase i).erase j
  spoke : ∀ a ∈ tips F s G r U i ∪ tips F s G r U j, ∀ b ∈ ({i,j} : Finset α),
    Contains G l {h,b,a}

theorem Need.clasp (a : Need F M s G r U) (l : i ∈ U) (m : j ∈ U)
    (x0 : x ∈ tips F s G r U i) (y0 : y ∈ tips F s G r U j)
    (n : x ≠ y) :
    ∀ b ∈ tips F s G r U i ∪ tips F s G r U j, b = x ∨ b = y := by
  intro b z
  rcases a.classify with p|⟨t,u,_,p⟩
  · exact (mem_union.mp z).imp (p.unique l · x0) (p.unique m · y0)
  have f := p i l x0
  have g := p j m y0
  have h := (mem_union.mp z).elim (fun c => p _ l c) (fun c => p _ m c)
  simp only [mem_insert,mem_singleton] at f g h
  grind

end Sauer.Products.Main
