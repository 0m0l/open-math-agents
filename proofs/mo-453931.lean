import OMAStatements.S_mo_453931
import Mathlib
open Polynomial Set Topology
open scoped BigOperators

private noncomputable def polyR {n : ℕ} (r : Fin n → ℝ) : ℂ[X] := ∏ i, (X - C (r i : ℂ))

private lemma uniqR {n : ℕ} {r s : Fin n → ℝ} (hr : Antitone r) (hs : Antitone s) (h : polyR r = polyR s) : r = s := by
  classical
  let m (u : Fin n → ℝ) : Multiset ℂ := ↑(List.ofFn (fun i => (u i : ℂ)))
  have hm (u : Fin n → ℝ) : (polyR u).roots = m u := by
    rw [← roots_multiset_prod_X_sub_C (m u)]
    simp [m, List.map_ofFn, List.prod_ofFn, polyR, Function.comp_def]
  have eqm := (hm r).symm.trans ((congrArg Polynomial.roots h).trans (hm s))
  have perm := (Multiset.coe_eq_coe.mp eqm).map Complex.re
  simp only [List.map_ofFn, Function.comp_def, Complex.ofReal_re] at perm
  exact List.ofFn_injective (List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_ofFn.mpr fun _ _ hij => hr hij.le) (List.pairwise_ofFn.mpr fun _ _ hij => hs hij.le) perm)

private lemma partR {T : Type} [TopologicalSpace T] {n : ℕ} (p : T → ℂ[X]) (hp : ∀ w, Continuous fun t => (p t).eval w) (hh : ∀ t, ∃ r : Fin n → ℝ, p t = polyR r) : ∃ r : T → Fin n → ℝ, Continuous r ∧ (∀ t, Antitone (r t)) ∧ ∀ t, p t = polyR (r t) := by
  classical
  choose u hu using hh
  let e (t : T) := (Tuple.sort (fun i => OrderDual.toDual (u t i)))
  let r (t : T) := u t ∘ e t
  have hr (t : T) : Antitone (r t) := Tuple.monotone_sort (fun i => OrderDual.toDual (u t i))
  have he (t : T) : p t = polyR (r t) := (hu t).trans (Equiv.prod_comp (e t) (fun i => X - C (u t i : ℂ))).symm
  refine ⟨r, continuous_iff_continuousAt.mpr ?_, hr, he⟩
  intro x
  let B := ‖(p x).eval Complex.I‖ + 1
  let U := {t | ‖(p t).eval Complex.I‖ < B}
  have hx : x ∈ U := by simp [U, B]
  have hopen : IsOpen U := isOpen_lt (hp _).norm continuous_const
  let K := {v : Fin n → ℝ | Antitone v} ∩ Icc (fun _ => -B) (fun _ => B)
  have hc : IsClosed {v : Fin n → ℝ | Antitone v} := by
    have eq : {v : Fin n → ℝ | Antitone v} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {v | v j ≤ v i} := by ext; simp [Antitone]
    rw [eq]; exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (continuous_apply j) (continuous_apply i)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_left hc)
  let f (v : K) (w : ℂ) := (polyR v.val).eval w
  have cf : Continuous f := by
    apply continuous_pi; intro w; simp only [f, polyR, eval_prod, eval_sub, eval_X, eval_C]
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val))
  have inj : Function.Injective f := by
    intro a b hab; apply Subtype.ext; apply uniqR a.property.1 b.property.1; apply Polynomial.funext; intro w; exact congrFun hab w
  have memK (t : U) : r t ∈ K := by
    have hb (i : Fin n) : |r t i| ≤ ‖(p t.val).eval Complex.I‖ := by
      let g (j : Fin n) := ‖Complex.I - (r t j : ℂ)‖₊
      have hg (j) : 1 ≤ g j := by
        change (1 : ℝ) ≤ ‖_‖
        simpa using Complex.abs_im_le_norm (Complex.I - (r t j : ℂ))
      have h1 := Finset.single_le_prod' (s := Finset.univ) (fun j _ => hg j) (Finset.mem_univ i)
      have h2 : |r t i| ≤ ‖Complex.I - (r t i : ℂ)‖ := by simpa using Complex.abs_re_le_norm (Complex.I - (r t i : ℂ))
      rw [he]; simpa [polyR, eval_prod, NNReal.coe_prod, g] using h2.trans (show (g i : ℝ) ≤ ↑(∏ j, g j) by exact_mod_cast h1)
    have ht : ‖(p t.val).eval Complex.I‖ < B := t.property
    exact ⟨hr _, fun i => (abs_le.mp ((hb i).trans ht.le)).1, fun i => (abs_le.mp ((hb i).trans ht.le)).2⟩
  let g (t : U) : K := ⟨r t, memK t⟩
  have cg : Continuous g := by
    apply (cf.isClosedEmbedding inj).isInducing.continuous_iff.mpr
    apply continuous_pi; intro w
    change Continuous (fun t : U => (polyR (r t.val)).eval w)
    simp_rw [← he]
    exact (hp w).comp continuous_subtype_val
  apply ContinuousOn.continuousAt (s := U) _ (hopen.mem_nhds hx)
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp cg)

theorem OMA.solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨fun p hp hh => partR p hp hh, ?_⟩
  intro a ha hh
  apply partR
  · intro w; simp only [Matrix.eval_charpoly]; fun_prop
  · exact fun t => ⟨_, (hh t).charpoly_eq⟩
