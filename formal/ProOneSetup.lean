import ProductBridge
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

structure Scene (F M : Family α) (s : Finset ι) (G : ι → Family α) : Prop
    extends Choices F M s G where
  size4 : Uniform 4 F
  two : ∀ l ∈ s, (G l).card ≤ 2

structure Sole (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) : Prop extends Scene F M s G where
  index : r ∈ s
  single : G r = {U}

structure Need (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (r : ι) (U : Finset α) : Prop extends Sole F M s G r U where
  full : ∀ i ∈ U, (tips F s G r U i).Nonempty
  diff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ w,
    tips F s G r U i = {w} → tips F s G r U j ≠ {w}

def Distinct (F : Family α) (s : Finset ι) (G : ι → Family α) (r : ι)
    (U : Finset α) : Prop := ∀ i ∈ U, ∃ w, tips F s G r U i = {w}

def Repeated (F : Family α) (s : Finset ι) (G : ι → Family α) (r : ι)
    (U : Finset α) (x y : α) : Prop :=
  x ≠ y ∧ ∀ i ∈ U, tips F s G r U i ⊆ {x,y}

omit [DecidableEq ι] in
theorem Sole.atG (a : Sole F M s G r U) : U ∈ G r := by rw [a.single];simp

omit [DecidableEq ι] in
theorem Sole.sizeU (a : Sole F M s G r U) : U.card = 4 :=
  a.size4 _ (a.valid _ a.index a.atG)

omit [DecidableEq ι] in
theorem Scene.share (a : Scene F M s G) (l' : l ∈ s) (g' : g ∈ s)
    (i : P ∈ G l) (j : Q ∈ G g) (f : B.card = 3) (p : B ⊆ P) (q : B ⊆ Q) : l = g := by
  by_contra n
  have x := a.size4 _ (a.valid _ l' i)
  have y := a.size4 _ (a.valid _ g' j)
  exact a.separate _ l' _ g' n _ i _ j
    (touching_face (x.trans y.symm) (by rw [x,f]) p q)

omit [DecidableEq ι] in
theorem Need.choose (a : Need F M s G r U) (l : i ∈ U) (m : j ∈ U) (n : i ≠ j) :
    ∃ w ∈ tips F s G r U i, ∃ t ∈ tips F s G r U j, w ≠ t := by
  by_contra! h
  obtain ⟨x,b⟩ := a.full i l
  obtain ⟨y,c⟩ := a.full j m
  have v := h _ b _ c
  subst y
  exact a.diff _ l _ m n x
    (Subset.antisymm (fun _ z => mem_singleton.mpr (h _ z _ c)) (singleton_subset_iff.mpr b))
    (Subset.antisymm (fun _ z => mem_singleton.mpr (h _ b _ z).symm) (singleton_subset_iff.mpr c))

end Sauer.Products.Main
