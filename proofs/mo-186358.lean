import OMAStatements.S_mo_186358
import Mathlib

open OMA.S_mo_186358
open scoped Pointwise

private theorem fil_le {B : Type*} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (n : ℕ) : pdFiltration δ (n+1) ≤ J := by
  apply Ideal.span_le.mpr
  rintro z ⟨k,x,m,hx,hm,hw,rfl⟩
  have hk : k ≠ 0 := by rintro rfl; simp at hw
  exact Ideal.prod_mem J (Finset.mem_univ ⟨0,Nat.pos_of_ne_zero hk⟩)
    (δ.dpow_mem (Nat.ne_of_gt (hm _)) (hx _))

private theorem pow_le_fil {B : Type*} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (r : ℕ) : J ^ r ≤ pdFiltration δ r := by
  rw [show J ^ r = Ideal.span ((J : Set B) ^ r) from Submodule.pow_eq_span_pow_set J r]
  apply Ideal.span_le.mpr
  intro z hz
  obtain ⟨x,hx⟩ := Set.mem_pow.mp hz
  apply Ideal.subset_span
  refine ⟨r,fun i => x i,fun _ => 1,fun i => (x i).property,fun _ => Nat.zero_lt_one,by simp,?_⟩
  rw [← hx, List.prod_ofFn]
  exact Finset.prod_congr rfl (fun i _ => (δ.dpow_one (x i).property).symm)

private theorem nilq {R : Type*} [CommRing R] {X Y : Ideal R} (h : X ≤ Y) {r : ℕ} (hp : Y ^ r ≤ X) :
    (∀ z, Ideal.Quotient.factor h z = 0 → z ^ r = 0) ∧ ∀ {K : Type*} [CommRing K] [IsReduced K] (q : (R ⧸ X) →+* K), ∃ l : (R ⧸ Y) →+* K, l.comp (Ideal.Quotient.factor h) = q := by
  have N (z) (hz : Ideal.Quotient.factor h z = 0) : z ^ r = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hp (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hz) r)
  refine ⟨N, fun q => ⟨Ideal.Quotient.lift Y (q.comp (Ideal.Quotient.mk X)) fun x hx => IsNilpotent.eq_zero ⟨r, by simpa using congrArg q (N _ (Ideal.Quotient.eq_zero_iff_mem.mpr hx))⟩, ?_⟩⟩
  ext x
  rfl
 theorem OMA.solution : type_of% @OMA.S_mo_186358.main := by
  intro A B _ _ I J f δ e he hf n
  have hA : I ^ (n + 1) ≤ I := Ideal.pow_le_self (by omega)
  have hB := fil_le δ n
  have hpow := pow_le_fil δ (n + 1)
  have hm : Ideal.map f (I ^ (n + 1)) ≤ pdFiltration δ (n + 1) := by rw [Ideal.map_pow]; exact (pow_le_pow_left' hf _).trans hpow
  let g := Ideal.Quotient.lift (I ^ (n + 1)) ((Ideal.Quotient.mk (pdFiltration δ (n + 1))).comp f)
    fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (hm (Ideal.mem_map_of_mem f hx))
  have C y : Ideal.Quotient.factor hB (g y) = e (Ideal.Quotient.factor hA y) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (DFunLike.congr_fun he y).symm
  refine ⟨g, rfl, fun z => ?_, fun {K} _ _ => ⟨fun q₁ q₂ hq => ?_, fun q => ?_⟩⟩
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.factor hB z))
    refine ⟨_, (Polynomial.monic_X_sub_C (Ideal.Quotient.mk _ y)).pow (n + 1), ?_⟩
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    refine (nilq.{_, 0} hB hpow).1 _ ?_
    rw [map_sub, sub_eq_zero, C]
    exact (e.apply_symm_apply _).symm.trans (congrArg e hy.symm)
  · obtain ⟨l₁, rfl⟩ := (nilq hB hpow).2 q₁
    obtain ⟨l₂, rfl⟩ := (nilq hB hpow).2 q₂
    congr 1
    ext z
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk J z))
    simpa [C, hy] using DFunLike.congr_fun hq (Ideal.Quotient.mk _ y)
  · obtain ⟨l, rfl⟩ := (nilq hA le_rfl).2 q
    exact ⟨(l.comp e.symm.toRingHom).comp (Ideal.Quotient.factor hB), RingHom.ext fun z => by simp [C]⟩
