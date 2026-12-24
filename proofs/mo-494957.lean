import OMAStatements.S_mo_494957
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field

/-!
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Crux. Natural observations are controlled by the generic square-zero
element of R[ε], while every real point annihilates it. In finite nearest
rounding, strict comparisons with the other codes persist simultaneously
on a neighbourhood. No continuity of the rounding map is needed.
-/

open Filter Topology DualNumber TrivSqZeroExt OMA.S_mo_494957
noncomputable section
namespace Resolution

variable {R : Type} [CommRing R]

abbrev probe (R : Type) [CommRing R] := CommAlgCat.of R (DualNumber R)

lemma coeffs (a b : R) :
    let z : DualNumber R := jet a b (probe R) ε
    (z.fst,z.snd) = (a,b) := by
  change ((inl a + inl b * ε : DualNumber R).fst,
    (inl a + inl b * ε : DualNumber R).snd) = (a,b)
  simp

lemma natural (R : Type) [CommRing R] : naturalKL R := by
  intro f hf
  let e : {x : probe R // x ^ 2 = 0} := ⟨ε, eps_pow_two⟩
  let z : DualNumber R := f (probe R) e
  refine ⟨(z.fst,z.snd), ?_, ?_⟩
  · intro A x
    let data : {p : (R →ₐ[R] A) × A // p.2 * p.2 = 0 ∧ ∀ a, Commute p.2 (p.1 a)} :=
      ⟨(Algebra.ofId R A,x.val),by simpa [pow_two] using x.property,fun a => Commute.all _ _⟩
    let g : DualNumber R →ₐ[R] A := DualNumber.lift data
    have hg : g e.val = x.val := DualNumber.lift_apply_eps data
    have hs : f A x = g z := by
      have hh := hf (probe R) A g e
      exact (congrArg (f A) (Subtype.ext hg.symm)).trans hh.symm
    rw [hs]
    exact DualNumber.lift_apply_apply data z
  · rintro ⟨a,b⟩ h
    have hz : z = jet a b (probe R) ε := h (probe R) e
    exact (coeffs a b).symm.trans (congrArg (fun w : DualNumber R => (w.fst,w.snd)) hz.symm)

lemma impossible (R : Type) [CommRing R] [Nontrivial R] : ¬ setKL R := by
  classical
  intro h
  obtain ⟨⟨a,b⟩,hab,_⟩ := h (fun x => if x.val = 0 then 0 else 1)
  have ha : a = 0 := by simpa using (hab ⟨0, by simp⟩).symm
  have trivialD (x : {r : R // r ^ 2 = 0}) : x.val = 0 := by
    by_contra hn
    have hx : (1 : R) = b * x.val := by simpa [ha,hn] using hab x
    exact hn (calc
      x.val = 1 * x.val := (one_mul _).symm
      _ = b * (x.val ^ 2) := by rw [hx, mul_assoc, pow_two]
      _ = 0 := by rw [x.property,mul_zero])
  have eq : ((0,0) : R × R) = (0,1) :=
    (h (fun _ => 0)).unique (fun _ => by simp) (fun x => by simp [trivialD x])
  exact zero_ne_one (congrArg Prod.snd eq)

lemma cell {S : Finset ℝ} {q : ℝ → ℝ} (hq : rounds S q) {a : ℝ} (ha : a ∈ S) :
    ∀ᶠ x in 𝓝 a, q x = a := by
  have h : ∀ᶠ x in 𝓝 a, ∀ b ∈ S, b ≠ a → |x - a| < |x - b| := by
    refine (eventually_all_finset S).mpr fun b hb => ?_
    by_cases hba : b = a
    · simp [hba]
    have gt : |a - a| < |a - b| := by
      rw [sub_self, abs_zero]
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hba))
    have h₁ : Continuous (fun x : ℝ => |x-a|) := (continuous_id.sub continuous_const).abs
    have h₂ : Continuous (fun x : ℝ => |x-b|) := (continuous_id.sub continuous_const).abs
    exact ((isOpen_lt h₁ h₂).eventually_mem gt).mono fun _ e _ => e
  filter_upwards [h] with x hx
  exact by_contra fun hne => (not_lt_of_ge ((hq x).2 a ha)) (hx (q x) (hq x).1 hne)

lemma obs {S : Finset ℝ} {q : ℝ → ℝ} (hq : rounds S q) {a : ℝ} (ha : a ∈ S)
    (b : ℝ) (A : CommAlgCat.{0} ℝ) (x : A) (hx : x^2 = 0) (φ : A →ₐ[ℝ] ℝ) :
    q (φ (jet a b A x)) = a := by
  have hz : φ x = 0 := by
    have h : φ x ^ 2 = 0 := by rw [← map_pow, hx, map_zero]
    simpa using h
  simpa [jet, hz] using (cell hq ha).self_of_nhds

end Resolution

open Resolution

theorem OMA.solution : type_of% @OMA.S_mo_494957.main := by
  refine ⟨natural, impossible, ?_⟩
  intro S q hq n p v hp hS hv hn
  refine ⟨?_, ?_, fun A x hx φ i => obs hq (hS i) _ A x hx φ, ?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hp.1 j).le)).mpr
      ⟨i, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi) (hp.1 i)⟩
  · have H : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p i + t * v i ∧ q (p i + t * v i) = p i := by
      refine eventually_all.mpr fun i => ?_
      have ht : Tendsto (fun t => p i + t * v i) (𝓝 (0:ℝ)) (𝓝 (p i)) := by
        have hc : Continuous (fun t : ℝ => p i + t * v i) := continuous_const.add (continuous_id.mul continuous_const)
        simpa using hc.tendsto 0
      exact ht.eventually ((lt_mem_nhds (hp.1 i)).and (cell hq (hS i)))
    filter_upwards [H] with t ht
    exact ⟨⟨fun i => (ht i).1, by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      hv, hp.2, mul_zero, add_zero]⟩, fun i => (ht i).2⟩
  · intro w hw
    funext i
    have he := hw (probe ℝ) ε eps_pow_two i
    exact congrArg Prod.snd ((coeffs (p i) (v i)).symm.trans
      ((congrArg (fun z : DualNumber ℝ => (z.fst,z.snd)) he).trans (coeffs (p i) (w i))))
