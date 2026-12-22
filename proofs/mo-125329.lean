import OMAStatements.S_mo_125329
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Support

namespace OMA.Mo125329Helpers

open OMA.S_mo_125329

private lemma comap_mono_iff {p : ℕ} (hp : p.Prime) {R S : Type}
    [CommRing R] [CommRing S] (φ : R →+* S) (hφ : IsFIsomorphism p φ)
    (Q₁ Q₂ : Ideal S) (hQ₂ : Q₂.IsPrime) :
    Ideal.comap φ Q₁ ≤ Ideal.comap φ Q₂ ↔ Q₁ ≤ Q₂ := by
  constructor
  · intro h y hy₁
    obtain ⟨n, x, hx⟩ := hφ.2 y
    have hx₁ : x ∈ Ideal.comap φ Q₁ := by
      rw [Ideal.mem_comap, hx]
      exact Q₁.pow_mem_of_mem hy₁ _ (Nat.pow_pos hp.pos)
    have hx₂ := h hx₁
    rw [Ideal.mem_comap, hx] at hx₂
    exact (hQ₂.pow_mem_iff_mem (p ^ n) (Nat.pow_pos hp.pos)).mp hx₂
  · exact fun h => Ideal.comap_mono h

private lemma exists_prime_comap {p : ℕ} (hp : p.Prime) {R S : Type}
    [CommRing R] [CommRing S] [CharP S p] (φ : R →+* S)
    (hφ : IsFIsomorphism p φ) (P : Ideal R) (hP : P.IsPrime) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Ideal.comap φ Q = P := by
  haveI : Fact p.Prime := ⟨hp⟩
  have kernel_mem (x : R) (hx : φ x = 0) : x ∈ P := by
    obtain ⟨n, hn⟩ := hφ.1 x hx
    apply (hP.pow_mem_iff_mem (p ^ n) (Nat.pow_pos hp.pos)).mp
    rw [hn]
    exact P.zero_mem
  let Q : Ideal S :=
    { carrier := {y : S | ∃ n : ℕ, ∃ x ∈ P, φ x = y ^ (p ^ n)}
      zero_mem' := ⟨0, 0, P.zero_mem, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨n₁, x₁, hx₁, h₁⟩ ⟨n₂, x₂, hx₂, h₂⟩
        refine ⟨max n₁ n₂, x₁ ^ (p ^ (max n₁ n₂ - n₁)) + x₂ ^ (p ^ (max n₁ n₂ - n₂)), ?_, ?_⟩
        · exact P.add_mem (P.pow_mem_of_mem hx₁ _ (Nat.pow_pos hp.pos))
            (P.pow_mem_of_mem hx₂ _ (Nat.pow_pos hp.pos))
        · rw [map_add, map_pow, map_pow, h₁, h₂, add_pow_char_pow]
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          rw [Nat.add_sub_of_le (le_max_left n₁ n₂), Nat.add_sub_of_le (le_max_right n₁ n₂)]
      smul_mem' := by
        rintro s y ⟨n, x, hx, hxy⟩
        obtain ⟨m, r, hrs⟩ := hφ.2 s
        refine ⟨m + n, r ^ (p ^ n) * x ^ (p ^ m), ?_, ?_⟩
        · exact P.mul_mem_left _ (P.pow_mem_of_mem hx _ (Nat.pow_pos hp.pos))
        · rw [smul_eq_mul, map_mul, map_pow, map_pow, hrs, hxy, mul_pow,
            ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm n m] }
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨n, x, hx, h1⟩
    rw [one_pow] at h1
    have h1x : 1 - x ∈ P := kernel_mem _ (by rw [map_sub, map_one, h1, sub_self])
    have h1mem : (1 : R) ∈ P := by simpa using P.add_mem h1x hx
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1mem)
  · rintro y₁ y₂ ⟨n, x, hx, hxy⟩
    obtain ⟨m₁, r₁, hr₁⟩ := hφ.2 y₁
    obtain ⟨m₂, r₂, hr₂⟩ := hφ.2 y₂
    have h0 : φ (r₁ ^ (p ^ (n + m₂)) * r₂ ^ (p ^ (n + m₁)) - x ^ (p ^ (m₁ + m₂))) = 0 := by
      rw [map_sub, map_mul, map_pow, map_pow, map_pow, hr₁, hr₂, hxy]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      have h1 : m₁ + (n + m₂) = n + (m₁ + m₂) := by omega
      have h2 : m₂ + (n + m₁) = n + (m₁ + m₂) := by omega
      rw [h1, h2, ← mul_pow, sub_self]
    have hmulP : r₁ ^ (p ^ (n + m₂)) * r₂ ^ (p ^ (n + m₁)) ∈ P := by
      have hx' : x ^ (p ^ (m₁ + m₂)) ∈ P := P.pow_mem_of_mem hx _ (Nat.pow_pos hp.pos)
      simpa using P.add_mem (kernel_mem _ h0) hx'
    rcases hP.mem_or_mem hmulP with h1 | h2
    · left
      exact ⟨m₁, r₁, (hP.pow_mem_iff_mem (p ^ (n + m₂)) (Nat.pow_pos hp.pos)).mp h1, hr₁⟩
    · right
      exact ⟨m₂, r₂, (hP.pow_mem_iff_mem (p ^ (n + m₁)) (Nat.pow_pos hp.pos)).mp h2, hr₂⟩
  · ext x
    constructor
    · rintro ⟨n, z, hz, h⟩
      have hzP : x ^ (p ^ n) - z ∈ P := kernel_mem _ (by
        rw [map_sub, map_pow, ← h, sub_self])
      have hxp : x ^ (p ^ n) ∈ P := by simpa using P.add_mem hzP hz
      exact (hP.pow_mem_iff_mem (p ^ n) (Nat.pow_pos hp.pos)).mp hxp
    · intro hx
      exact ⟨0, x, hx, by simp⟩

private lemma fIso_comp {p : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (hφ : IsFIsomorphism p φ) (hψ : IsFIsomorphism p ψ) :
    IsFIsomorphism p (ψ.comp φ) := by
  constructor
  · intro x hx
    obtain ⟨m, hm⟩ := hψ.1 (φ x) hx
    rw [← map_pow] at hm
    obtain ⟨n, hn⟩ := hφ.1 (x ^ (p ^ m)) hm
    refine ⟨m + n, ?_⟩
    rwa [pow_add, pow_mul]
  · intro z
    obtain ⟨m, y, hy⟩ := hψ.2 z
    obtain ⟨n, x, hx⟩ := hφ.2 y
    refine ⟨m + n, x, ?_⟩
    change ψ (φ x) = z ^ (p ^ (m + n))
    rw [hx, map_pow, hy, ← pow_mul, ← pow_add]

private lemma fIso_fin_pi {p : ℕ} (hp : p.Prime) (n : ℕ) (R S : Fin n → Type)
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    (φ : ∀ i, R i →+* S i) (hφ : ∀ i, IsFIsomorphism p (φ i)) :
    IsFIsomorphism p (RingHom.pi (fun i => (φ i).comp (Pi.evalRingHom R i))) := by
  constructor
  · intro x hx
    have hxi : ∀ i, φ i (x i) = 0 := fun i => congr_fun hx i
    choose k hk using fun i => (hφ i).1 (x i) (hxi i)
    refine ⟨Finset.univ.sup k, funext fun i => ?_⟩
    have hle : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
    have hpow : p ^ Finset.univ.sup k = p ^ k i * p ^ (Finset.univ.sup k - k i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [Pi.pow_apply, Pi.zero_apply, hpow, pow_mul, hk i, zero_pow (pow_ne_zero _ hp.ne_zero)]
  · intro y
    choose k x hk using fun i => (hφ i).2 (y i)
    refine ⟨Finset.univ.sup k, fun i => (x i) ^ (p ^ (Finset.univ.sup k - k i)), funext fun i => ?_⟩
    have hle : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
    have hpow : p ^ Finset.univ.sup k = p ^ k i * p ^ (Finset.univ.sup k - k i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    change φ i ((x i) ^ (p ^ (Finset.univ.sup k - k i))) = (y i) ^ (p ^ Finset.univ.sup k)
    rw [map_pow, hk i, ← pow_mul, ← hpow]

private lemma quillen_top_bijective {p : ℕ} {G : Type} [Group G] (Q : QuillenSystem p G)
    (htop : IsElemAbelian p (⊤ : Subgroup G)) :
    letI := Q.commRingH; letI := Q.commRingObj
    Function.Bijective (Q.res ⟨⊤, htop⟩) → Function.Bijective (quillenRes Q) := by
  letI := Q.commRingH; letI := Q.commRingObj
  intro hbij
  constructor
  · intro x₁ x₂ h
    exact hbij.1 (congr_fun (congr_arg Subtype.val h) ⟨⊤, htop⟩)
  · intro f
    obtain ⟨x, hx⟩ := hbij.2 (f.1 ⟨⊤, htop⟩)
    refine ⟨x, Subtype.ext (funext fun E => ?_)⟩
    change Q.res E x = f.1 E
    rw [← Q.res_incl (E₁ := E) (E₂ := ⟨⊤, htop⟩) le_top x, hx]
    exact f.2.1 E ⟨⊤, htop⟩ le_top

private lemma quillen_torsion_free {p : ℕ} {G : Type} [Group G] (Q : QuillenSystem p G)
    (htf : ∀ g : G, g ^ p = 1 → g = 1) (hbot : IsElemAbelian p (⊥ : Subgroup G)) :
    letI := Q.commRingH; letI := Q.commRingObj
    IsFIsomorphism p (quillenRes Q) ↔ IsFIsomorphism p (Q.res ⟨⊥, hbot⟩) := by
  letI := Q.commRingH; letI := Q.commRingObj
  haveI : Subsingleton {E : Subgroup G // IsElemAbelian p E} := by
    constructor
    intro E₁ E₂
    apply Subtype.ext
    ext g
    have hsub : ∀ E : {E : Subgroup G // IsElemAbelian p E}, g ∈ E.1 ↔ g = 1 := fun E =>
      ⟨fun hg => htf g (E.2.2 g hg), fun hg => hg ▸ E.1.one_mem⟩
    rw [hsub E₁, hsub E₂]
  constructor
  · intro ⟨hker, hsurj⟩
    constructor
    · intro x hx
      apply hker
      apply Subtype.ext
      funext E
      rw [Subsingleton.elim E ⟨⊥, hbot⟩]
      exact hx
    · intro y
      let fVal : ∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E :=
        fun E => (Subsingleton.elim ⟨⊥, hbot⟩ E) ▸ y
      have hf1 : ∀ E₁ E₂ (h : E₁.1 ≤ E₂.1), Q.incl h (fVal E₂) = fVal E₁ := by
        intro E₁ E₂ h
        obtain rfl := Subsingleton.elim ⟨⊥, hbot⟩ E₁
        obtain rfl := Subsingleton.elim ⟨⊥, hbot⟩ E₂
        exact Q.incl_id ⟨⊥, hbot⟩ y
      have hf2 : ∀ g E E' (h : ∀ x, x ∈ E'.1 ↔ g * x * g⁻¹ ∈ E.1),
          Q.conj g E E' h (fVal E) = fVal E' := by
        intro g E E' h
        obtain rfl := Subsingleton.elim ⟨⊥, hbot⟩ E
        obtain rfl := Subsingleton.elim ⟨⊥, hbot⟩ E'
        exact Q.conj_eq_id g ⟨⊥, hbot⟩ h (fun x hx => by
          rw [Subgroup.mem_bot.mp hx, mul_one, mul_inv_cancel]) y
      obtain ⟨n, x, hx⟩ := hsurj ⟨fVal, ⟨hf1, hf2⟩⟩
      exact ⟨n, x, congr_fun (congr_arg Subtype.val hx) ⟨⊥, hbot⟩⟩
  · intro ⟨hker, hsurj⟩
    constructor
    · intro x hx
      exact hker x (congr_fun (congr_arg Subtype.val hx) ⟨⊥, hbot⟩)
    · intro f
      obtain ⟨n, x, hx⟩ := hsurj (f.1 ⟨⊥, hbot⟩)
      refine ⟨n, x, Subtype.ext (funext fun E => ?_)⟩
      rw [Subsingleton.elim E ⟨⊥, hbot⟩]
      exact hx

private lemma evalZeroQuot_isFIso (p n : ℕ) (hp : p.Prime) :
    IsFIsomorphism p (evalZeroQuot p n hp) := by
  constructor
  · intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hf0 : f.coeff 0 = 0 := by
      simpa [evalZeroQuot, Polynomial.eval₂RingHom] using hq
    obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hf0
    refine ⟨n + 1, ?_⟩
    change (Ideal.Quotient.mk _ (Polynomial.X * g)) ^ (p ^ (n + 1)) = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨g ^ (p ^ (n + 1)), mul_pow _ _ _⟩
  · intro y
    exact ⟨0, Ideal.Quotient.mk _ (Polynomial.C y), by simp [evalZeroQuot]⟩

private lemma evalZeroQuot_pi_not_isFIso (p : ℕ) (hp : p.Prime) :
    ¬ IsFIsomorphism p
      (RingHom.pi (fun n => (evalZeroQuot p n hp).comp (Pi.evalRingHom (truncPolyQuot p) n))) := by
  intro h
  let x : ∀ n : ℕ, truncPolyQuot p n := fun n => Ideal.Quotient.mk _ Polynomial.X
  have hx0 : RingHom.pi
      (fun n => (evalZeroQuot p n hp).comp (Pi.evalRingHom (truncPolyQuot p) n)) x = 0 := by
    funext n
    change evalZeroQuot p n hp (Ideal.Quotient.mk _ Polynomial.X) = 0
    simp [evalZeroQuot]
  obtain ⟨k, hk⟩ := h.1 x hx0
  have hxk : (x k) ^ (p ^ k) = 0 := congr_fun hk k
  change (Ideal.Quotient.mk _ Polynomial.X) ^ (p ^ k) = 0 at hxk
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hxk
  obtain ⟨q, hq⟩ := hxk
  have hcoeff := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (p ^ k)) hq
  have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hcoeff
  rw [if_neg (not_le_of_gt hlt)] at hcoeff
  haveI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hcoeff

private lemma finset_sum_pow_char_pow {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    [CharP R p] (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k hp.ne_zero)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

private lemma powSubHom_apply (p n : ℕ) (f : Polynomial (ZMod p)) :
    powSubHom p n f =
      ∑ i ∈ f.support, Polynomial.C (f.coeff i) * Polynomial.X ^ (i * p ^ (n + 1)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  simp only [powSubHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    ← pow_mul, Nat.mul_comm]

private lemma powSubHom_coeff_mul (p n : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (j : ℕ) :
    (powSubHom p n f).coeff (j * p ^ (n + 1)) = f.coeff j := by
  rw [powSubHom_apply, Polynomial.finsetSum_coeff]
  have hd : 0 < p ^ (n + 1) := Nat.pow_pos hp.pos
  have hsum : (∑ i ∈ f.support,
      (Polynomial.C (f.coeff i) * Polynomial.X ^ (i * p ^ (n + 1))).coeff (j * p ^ (n + 1))) =
      ∑ i ∈ f.support, if i = j then f.coeff i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (Nat.mul_right_cancel hd h1.symm))
    · exact False.elim (h1 (h2 ▸ rfl))
    · rfl
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hj).symm

private lemma powSubHom_isFIso (p n : ℕ) (hp : p.Prime) :
    IsFIsomorphism p (powSubHom p n) := by
  constructor
  · intro f hf
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    ext j
    have hcoeff := congr_arg (fun g : Polynomial (ZMod p) => g.coeff (j * p ^ (n + 1))) hf
    simpa [powSubHom_coeff_mul p n hp] using hcoeff
  · intro g
    refine ⟨n + 1, ∑ i ∈ g.support, Polynomial.C ((g.coeff i) ^ (p ^ (n + 1))) * Polynomial.X ^ i, ?_⟩
    have hpow :
        powSubHom p n
          (∑ i ∈ g.support, Polynomial.C ((g.coeff i) ^ (p ^ (n + 1))) * Polynomial.X ^ i) =
        ∑ i ∈ g.support, (Polynomial.C (g.coeff i) * Polynomial.X ^ i) ^ (p ^ (n + 1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, mul_pow]
      simp only [powSubHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
        ← pow_mul, Nat.mul_comm]
    rw [hpow, ← finset_sum_pow_char_pow hp (n + 1) g.support, ← g.as_sum_support_C_mul_X_pow]

private lemma powSubHom_pi_not_isFIso (p : ℕ) (hp : p.Prime) :
    ¬ IsFIsomorphism p
      (RingHom.pi (fun n =>
        (powSubHom p n).comp (Pi.evalRingHom (fun _ => Polynomial (ZMod p)) n))) := by
  intro h
  obtain ⟨k, x, hx⟩ := h.2 (fun _ => Polynomial.X)
  have hxk : powSubHom p k (x k) = Polynomial.X ^ (p ^ k) := congr_fun hx k
  have hcoeff := congr_arg (fun f : Polynomial (ZMod p) => f.coeff (p ^ k)) hxk
  have h0 : (powSubHom p k (x k)).coeff (p ^ k) = 0 := by
    rw [powSubHom_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa only [Nat.zero_mul] using (pow_ne_zero k hp.ne_zero : p ^ k ≠ 0)
    · have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
      have hle : p ^ (k + 1) ≤ i * p ^ (k + 1) := Nat.le_mul_of_pos_left _ hi
      exact ne_of_lt (lt_of_lt_of_le hlt hle)
  rw [h0, Polynomial.coeff_X_pow_self] at hcoeff
  haveI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hcoeff.symm

end OMA.Mo125329Helpers

theorem OMA.solution : type_of% @OMA.S_mo_125329.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R S _ _ _ _ φ hφ
    refine ⟨fun P hP => ?_, fun Q₁ Q₂ _ hQ₂ =>
      OMA.Mo125329Helpers.comap_mono_iff hp φ hφ Q₁ Q₂ hQ₂⟩
    obtain ⟨Q, hQ, hcomap⟩ := OMA.Mo125329Helpers.exists_prime_comap hp φ hφ P hP
    refine ⟨Q, ⟨hQ, hcomap⟩, fun Q' ⟨hQ', hcomap'⟩ => le_antisymm ?_ ?_⟩
    · exact (OMA.Mo125329Helpers.comap_mono_iff hp φ hφ Q' Q hQ).mp
        (by rw [hcomap, hcomap'])
    · exact (OMA.Mo125329Helpers.comap_mono_iff hp φ hφ Q Q' hQ').mp
        (by rw [hcomap, hcomap'])
  · intro p R S T _ _ _ φ ψ hφ hψ
    exact OMA.Mo125329Helpers.fIso_comp φ ψ hφ hψ
  · intro p hp n R S _ _ φ hφ
    exact OMA.Mo125329Helpers.fIso_fin_pi hp n R S φ hφ
  · intro p G _ Q
    exact ⟨fun htop => OMA.Mo125329Helpers.quillen_top_bijective Q htop,
      fun htf hbot => OMA.Mo125329Helpers.quillen_torsion_free Q htf hbot⟩
  · intro p hp
    exact ⟨fun n => OMA.Mo125329Helpers.evalZeroQuot_isFIso p n hp,
      OMA.Mo125329Helpers.evalZeroQuot_pi_not_isFIso p hp⟩
  · intro p hp
    exact ⟨fun n => OMA.Mo125329Helpers.powSubHom_isFIso p n hp,
      OMA.Mo125329Helpers.powSubHom_pi_not_isFIso p hp⟩
