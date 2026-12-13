import OMAStatements.S_mo_371104
import Mathlib

/-!
If x is outside the closure of {f ≤ a} then a < f x, so g ≤ f. The complement of that
closure is an open neighbourhood of x on which a stays in the defining set, so g is
lower semicontinuous. If h ≤ f is lower semicontinuous and c < h x, the neighbourhood
{c < h} of x misses {f ≤ c}, so c ≤ g x; hence h x ≤ g x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _ f g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hy
    obtain ⟨a, ha, hya⟩ := lt_sSup_iff.1 hy
    have ha' : x ∉ closure {z | f z ≤ a} := ha
    have ho : IsOpen (closure {z | f z ≤ a})ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [ho.mem_nhds ha'] with z hz
    exact lt_of_lt_of_le hya
      (le_sSup (show a ∈ {b : EReal | z ∉ closure {w | f w ≤ b}} from hz))
  · intro x
    apply sSup_le
    intro a ha
    have ha' : x ∉ closure {z | f z ≤ a} := ha
    by_contra hlt
    exact ha' (subset_closure (show x ∈ {z | f z ≤ a} from (not_le.1 hlt).le))
  · intro h hmem x
    obtain ⟨hh, hhf⟩ := hmem
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    apply le_sSup
    show x ∉ closure {y | f y ≤ c}
    intro hx
    rw [mem_closure_iff_nhds] at hx
    obtain ⟨z, hz1, hz2⟩ := hx _ (hh x c hc)
    exact (lt_irrefl c) (lt_of_lt_of_le hz1 ((hhf z).trans hz2))
