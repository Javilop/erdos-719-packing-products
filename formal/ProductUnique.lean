import ProductReserve

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α : Type*} [DecidableEq α]
variable {F M X Y C : Family α} {U V T P Q : Finset α}

variable {x y i j w t j' t' : α} {H : Finset α}

/-- An ordered pair of touching rows can witness at most one
other swap for a fixed first swap, labels included. -/
theorem witness_unique (h : H.card = 3) (x0 : x ∉ H) (y0 : y ∉ H)
    (u : U.card = 4) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (w0 : w ∉ U) (t0 : t ∉ U) (wt : w ≠ t)
    (px : ¬ Touch U (insert x H)) (qy : ¬ Touch U (insert y H))
    (p : Touch (swapOne U i w) (insert x H))
    (q : Touch (swapOne U j t) (insert y H))
    (pn : ¬ Touch (swapOne U i w) (insert y H))
    (qn : ¬ Touch (swapOne U j t) (insert x H))
    (hj' : j' ∈ U) (ne' : i ≠ j') (t0' : t' ∉ U) (wt' : w ≠ t')
    (q' : Touch (swapOne U j' t') (insert y H))
    (qn' : ¬ Touch (swapOne U j' t') (insert x H)) :
    j = j' ∧ t = t' := by
  have E := forms h x0 y0 u hi hj ne w0 t0 wt px qy p q pn qn
  have E' := forms h x0 y0 u hi hj' ne' w0 t0' wt' px qy p q' pn qn'
  rcases E with ⟨xw,yt,z⟩ | ⟨xj,_,a,_,e⟩ <;>
    rcases E' with ⟨xw',yt',z'⟩ | ⟨xj',_,a',ha',e'⟩
  · refine ⟨?_,yt.symm.trans yt'⟩
    by_contra jj
    have d : j ∈ (U.erase i).erase j' :=
      mem_erase.mpr ⟨jj,mem_erase.mpr ⟨ne.symm,hj⟩⟩
    rw [← z',z] at d
    exact (mem_erase.mp d).1 rfl
  · exact (w0 ((xj'.symm.trans xw) ▸ hj')).elim
  · exact (w0 ((xj.symm.trans xw') ▸ hj)).elim
  · refine ⟨xj.symm.trans xj',?_⟩
    have ta' : t ≠ a' := fun z => t0 (z.symm ▸ mem_of_mem_erase (mem_of_mem_erase ha'))
    have th : t ∈ H := by rw [e]; simp
    rw [e',mem_insert,mem_insert,mem_singleton] at th
    exact (th.resolve_left ta').resolve_left wt.symm

end Sauer.Products
