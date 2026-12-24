import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Prime power projection by Antigravity 62c1c436, extending the signed descent
of Codex 4e1cd5b1. Unit-invariant correlations suffice for the iteration.
-/

namespace RamifiedPow

open Finset AddMonoidAlgebra OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

section ModularAlgebra

noncomputable section

abbrev A (l a : ℕ) := AddMonoidAlgebra (ZMod l) (ZMod (l ^ a))

variable {l a : ℕ} [Fact l.Prime]

private instance cp (l a : ℕ) [Fact l.Prime] : CharP (A l a) l :=
  charP_of_injective_algebraMap (algebraMap (ZMod l) (A l a)).injective l

private def X (l a : ℕ) : A l a := AddMonoidAlgebra.single 1 1
private def t (l a : ℕ) : A l a := X l a - 1
private def rev (l a : ℕ) : A l a →+* A l a :=
  mapDomainRingHom (ZMod l) (-AddMonoidHom.id (ZMod (l ^ a)))

private lemma rev_single (x : ZMod (l ^ a)) (w : ZMod l) :
    rev l a (AddMonoidAlgebra.single x w) = AddMonoidAlgebra.single (-x) w := by
  rw [rev, mapDomainRingHom_apply, mapDomain_single]
  rfl

private lemma Xpow (n : ℕ) : X l a ^ n = AddMonoidAlgebra.single (n : ZMod (l ^ a)) (1 : ZMod l) := by
  rw [X, single_pow, one_pow, nsmul_eq_mul, mul_one]

private lemma nil : t l a ^ (l ^ a) = 0 := by
  rw [t, sub_pow_char_pow (p := l), Xpow, one_pow, ZMod.natCast_self, ← one_def, sub_self]

private lemma lead (k j : ℕ) (lo : k ≤ j) (hi : j < l ^ a) :
    (t l a ^ k).coeff j = if k = j then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    have e : (0 : ZMod (l ^ a)) = (j : ZMod (l ^ a)) ↔ 0 = j := by
      constructor
      · intro h
        have : NeZero (l ^ a) := ⟨pow_ne_zero a (Fact.out : l.Prime).ne_zero⟩
        simpa [ZMod.val_natCast_of_lt hi] using congrArg ZMod.val h
      · rintro rfl; simp
    simp only [pow_zero, one_def, coeff_single, Finsupp.single_apply, e]
  | succ k ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [pow_succ (t l a), show t l a = X l a - 1 from rfl, mul_sub, mul_one, coeff_sub,
      Finsupp.sub_apply, X, coeff_mul_single_apply, mul_one,
      show ((i + 1 : ℕ) : ZMod (l ^ a)) + -1 = i by simp,
      ← show t l a = AddMonoidAlgebra.single (1 : ZMod (l ^ a)) 1 - 1 from rfl,
      ih i (by omega) (by omega), ih (i + 1) (by omega) hi]
    rw [if_neg (show k ≠ i + 1 by omega), sub_zero]
    simp

private lemma nonzero {k : ℕ} (h : k < l ^ a) : t l a ^ k ≠ 0 := by
  intro z
  have ld := lead (l := l) (a := a) k k le_rfl h
  simp [z] at ld

private lemma reduce (x : A l a) : ∃ c : ZMod l, t l a ∣ x - algebraMap (ZMod l) (A l a) c := by
  induction x using AddMonoidAlgebra.induction_on with
  | of i =>
    refine ⟨1, ?_⟩
    rw [map_one, of_apply]
    change t l a ∣ AddMonoidAlgebra.single i 1 - 1
    have : NeZero (l ^ a) := ⟨pow_ne_zero a (Fact.out : l.Prime).ne_zero⟩
    have e := mul_geom_sum (X l a) i.val
    rw [Xpow, ZMod.natCast_zmod_val] at e
    exact ⟨_, e.symm⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact dvd_add hc hd
  | smul w x hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨w * c, ?_⟩
    rw [map_mul, Algebra.smul_def, ← mul_sub]
    exact dvd_mul_of_dvd_right hc _

private lemma alternative (x : A l a) : t l a ∣ x ∨ IsUnit x := by
  obtain ⟨c, hc⟩ := reduce x
  by_cases z : c = 0
  · left; simpa [z] using hc
  right
  have u := (isUnit_iff_ne_zero.mpr z).map (algebraMap (ZMod l) (A l a))
  have e : (x - algebraMap (ZMod l) (A l a) c) ^ (l ^ a) = 0 :=
    zero_dvd_iff.mp (by rw [← nil (l := l) (a := a)]; exact pow_dvd_pow_of_dvd hc _)
  rw [sub_pow_char_pow (p := l)] at e
  exact (isUnit_pow_iff (pow_ne_zero a (Fact.out : l.Prime).ne_zero)).mp
    ((sub_eq_zero.mp e).symm ▸ u.pow (l ^ a))

private lemma peel (x : A l a) (n : ℕ) :
    t l a ^ n ∣ x ∨ ∃ k < n, ∃ b : A l a, IsUnit b ∧ x = t l a ^ k * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨b, hb⟩ | ⟨k, hk, hh⟩
    · rcases alternative b with ⟨c, hc⟩ | u
      · left; exact ⟨c, by rw [hb, hc, pow_succ (t l a), mul_assoc]⟩
      · right; exact ⟨n, by omega, b, u, hb⟩
    · right; exact ⟨k, by omega, hh⟩

private lemma descent_pow (x : A l a) (hl3 : 3 ≤ l) (ha : 2 ≤ a)
    (z : x * rev l a x * t l a ^ (l ^ (a - 1)) = 0) :
    t l a ^ (l ^ (a - 1)) ∣ x := by
  rcases peel x (l ^ (a - 1)) with hd | ⟨k, hk, b, u, hb⟩
  · exact hd
  have e : rev l a (t l a) * X l a = -t l a := by
    rw [t, map_sub, map_one, sub_mul, one_mul, X, rev_single, single_mul_single,
      neg_add_cancel, mul_one, ← one_def]
    ring
  have w := congrArg (fun y => y * X l a ^ k) z
  rw [hb, map_mul, map_pow] at w
  have d : t l a ^ (k + k + l ^ (a - 1)) * ((-1) ^ k * b * rev l a b) = 0 := by
    rw [pow_add (t l a), pow_add (t l a)]
    calc
      _ = (t l a ^ k * b * (rev l a (t l a) ^ k * rev l a b) * t l a ^ (l ^ (a - 1))) * X l a ^ k := by
        have v := congrArg (fun y => y ^ k) e
        rw [mul_pow, neg_pow] at v
        linear_combination -(t l a ^ k * b * rev l a b * t l a ^ (l ^ (a - 1))) * v
      _ = 0 := by simpa only [zero_mul] using w
  have U : IsUnit ((-1 : A l a) ^ k * b * rev l a b) :=
    (((isUnit_one.neg).pow k).mul u).mul (u.map _)
  have hlt : k + k + l ^ (a - 1) < l ^ a := by
    have hpow : l * l ^ (a - 1) = l ^ a := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3 : 3 * l ^ (a - 1) ≤ l ^ a := by rw [← hpow]; exact Nat.mul_le_mul_right _ hl3
    omega
  exact (nonzero (l := l) (a := a) hlt (U.mul_left_eq_zero.mp d)).elim

private lemma flatten_pow (ha : 2 ≤ a) (E : A l a)
    (inv : ∀ (u : (ZMod (l ^ a))ˣ) (z : ZMod (l ^ a)), E.coeff ((u : ZMod (l ^ a)) * z) = E.coeff z)
    (hn : E ^ (l ^ a) = 0) :
    E * t l a ^ (l ^ (a - 1)) = 0 := by
  have hl : l.Prime := Fact.out
  have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
  have hdiv : l ^ (a - 1) ∣ l ^ a := Nat.pow_dvd_pow l (Nat.sub_le a 1)
  let step : ZMod (l ^ a) := ((l ^ (a - 1) : ℕ) : ZMod (l ^ a))
  let c : ZMod l := E.coeff 0 - E.coeff step
  let D : A l a := E - AddMonoidAlgebra.single 0 c
  have hshift : ∀ z : ZMod (l ^ a), D.coeff (z + -step) = D.coeff z := by
    intro z
    have hstep_cast : ZMod.castHom hdiv (ZMod (l ^ (a - 1))) step = 0 := by
      show ZMod.castHom hdiv (ZMod (l ^ (a - 1))) ((l ^ (a - 1) : ℕ) : ZMod (l ^ a)) = 0
      rw [map_natCast, ZMod.natCast_self]
    have hD_top : ∀ w : ZMod (l ^ a), l ^ (a - 1) ∣ w.val → D.coeff w = E.coeff step := by
      intro w hw
      rw [show D = E - AddMonoidAlgebra.single 0 c from rfl, coeff_sub, Finsupp.sub_apply,
        coeff_single, Finsupp.single_apply]
      by_cases hw0 : w = 0
      · subst hw0; simp [c]
      rw [if_neg (Ne.symm hw0), sub_zero]
      obtain ⟨k, hk⟩ := hw
      have hnd : ¬ l ∣ k := by
        intro hlk
        have hfull : l ^ a ∣ w.val := by
          have hpow : l ^ a = l ^ (a - 1) * l := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          exact (dvd_of_eq hpow).trans (by rw [hk]; exact Nat.mul_dvd_mul_left _ hlk)
        exact hw0 (by rw [← ZMod.natCast_zmod_val w]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hfull)
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime k (l ^ a)).mpr
        ((hl.coprime_iff_not_dvd.mpr hnd).symm.pow_right a)
      have heq : (u : ZMod (l ^ a)) * step = w := by
        rw [hu]; dsimp [step]; rw [← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]
      exact heq ▸ inv u step
    by_cases htop : l ^ (a - 1) ∣ z.val
    · have htop' : l ^ (a - 1) ∣ (z + -step).val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hdiv (ZMod (l ^ (a - 1)))),
          ZMod.natCast_zmod_val, map_add, map_neg, hstep_cast, neg_zero, add_zero,
          ← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
        exact htop
      rw [hD_top _ htop', hD_top _ htop]
    · have hz0 : z ≠ 0 := fun h => htop (by rw [h, ZMod.val_zero]; exact dvd_zero _)
      have hz'0 : z + -step ≠ 0 := by
        intro h
        have h1 : z = step := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
        apply htop
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hdiv (ZMod (l ^ (a - 1)))),
          ZMod.natCast_zmod_val, h1, hstep_cast]
      -- Same exact `l`-adic valuation `m < a - 1`: both are unit multiples of `l ^ m`!
      let m := z.val.factorization l
      have hzv_pos : z.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero z).mp h)
      have hm_lt : m < a - 1 := by
        by_contra hge
        have : l ^ (a - 1) ∣ z.val :=
          (hl.pow_dvd_iff_le_factorization hzv_pos).mpr (by omega)
        exact htop this
      have hlm_dvd : l ^ m ∣ z.val := Nat.ordProj_dvd z.val l
      obtain ⟨q, hq⟩ := hlm_dvd
      have hnq : ¬ l ∣ q := by
        intro hlq
        have : l ^ (m + 1) ∣ z.val := by
          rw [hq, pow_succ]; exact Nat.mul_dvd_mul_left _ hlq
        have := (hl.pow_dvd_iff_le_factorization hzv_pos).mp this
        omega
      obtain ⟨u1, hu1⟩ := (ZMod.isUnit_iff_coprime q (l ^ a)).mpr
        ((hl.coprime_iff_not_dvd.mpr hnq).symm.pow_right a)
      have hz_eq : (u1 : ZMod (l ^ a)) * ((l ^ m : ℕ) : ZMod (l ^ a)) = z := by
        rw [hu1, ← Nat.cast_mul, mul_comm, ← hq, ZMod.natCast_zmod_val]
      let shift_q : ZMod (l ^ a) := (u1 : ZMod (l ^ a)) - ((l ^ (a - 1 - m) : ℕ) : ZMod (l ^ a))
      have hcop2 : shift_q.val.Coprime (l ^ a) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hl.coprime_iff_not_dvd]
        intro hld
        have h0 : ZMod.castHom ((dvd_pow_self l (by omega : a ≠ 0))) (ZMod l) shift_q = 0 := by
          rw [← ZMod.natCast_zmod_val shift_q, map_natCast, ZMod.natCast_eq_zero_iff]; exact hld
        have hstep0 : ZMod.castHom ((dvd_pow_self l (by omega : a ≠ 0))) (ZMod l)
            ((l ^ (a - 1 - m) : ℕ) : ZMod (l ^ a)) = 0 := by
          rw [map_natCast, ZMod.natCast_eq_zero_iff]
          exact dvd_pow_self l (by omega)
        have h0' : ZMod.castHom ((dvd_pow_self l (by omega : a ≠ 0))) (ZMod l)
            ((u1 : ZMod (l ^ a)) - ((l ^ (a - 1 - m) : ℕ) : ZMod (l ^ a))) = 0 := h0
        rw [map_sub, hstep0, sub_zero, hu1, map_natCast, ZMod.natCast_eq_zero_iff] at h0'
        exact hnq h0'
      obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime shift_q.val (l ^ a)).mpr hcop2
      have hu2_eq : (u2 : ZMod (l ^ a)) = shift_q := by rw [hu2, ZMod.natCast_zmod_val]
      have hz'_eq : (u2 : ZMod (l ^ a)) * ((l ^ m : ℕ) : ZMod (l ^ a)) = z + -step := by
        rw [hu2_eq]; dsimp [shift_q, step]
        rw [sub_mul, hz_eq, ← Nat.cast_mul, ← pow_add, show a - 1 - m + m = a - 1 by omega, sub_eq_add_neg]
      simp only [D, coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply,
        if_neg (Ne.symm hz'0), if_neg (Ne.symm hz0), sub_zero]
      rw [← hz'_eq, ← hz_eq, inv u2, inv u1]
  have kd : D * t l a ^ (l ^ (a - 1)) = 0 := by
    rw [t, sub_pow_char_pow (p := l), Xpow, one_pow, mul_sub, mul_one, sub_eq_zero]
    ext z
    rw [coeff_mul_single_apply, mul_one]
    exact hshift z
  have zc : c = 0 := by
    by_contra h
    have u : IsUnit (AddMonoidAlgebra.single (0 : ZMod (l ^ a)) c) := by
      apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single 0 (c⁻¹))
      rw [single_mul_single, zero_add, mul_inv_cancel₀ h, ← one_def]
    have ud : IsUnit (D ^ (l ^ a)) := by
      rw [show D = E - AddMonoidAlgebra.single 0 c from rfl, sub_pow_char_pow (p := l), hn, zero_sub]
      exact (u.pow _).neg
    have v := ((isUnit_pow_iff (pow_ne_zero a hl.ne_zero)).mp ud).mul_right_eq_zero.mp kd
    have hlt : l ^ (a - 1) < l ^ a := Nat.pow_lt_pow_right hl.one_lt (by omega)
    exact nonzero (l := l) (a := a) hlt v
  simpa [D, zc] using kd

theorem ramified_pow (x : A l a) (hl3 : 3 ≤ l) (ha : 2 ≤ a)
    (inv : ∀ (u : (ZMod (l ^ a))ˣ) (z : ZMod (l ^ a)),
      (x * rev l a x).coeff ((u : ZMod (l ^ a)) * z) = (x * rev l a x).coeff z)
    (hn : x ^ (l ^ a) = 0) :
    t l a ^ (l ^ (a - 1)) ∣ x :=
  descent_pow x hl3 ha (flatten_pow ha _ inv (by rw [mul_pow, hn, zero_mul]))

end

end ModularAlgebra

section FiberDescent

private def corr {M : ℕ} [NeZero M] (w : ZMod M → ℕ) (d : ZMod M) : ℕ :=
  ∑ z ∈ (univ : Finset (ZMod M × ZMod M)).filter (fun z => z.1 - z.2 = d), w z.1 * w z.2

/-- Single-step prime-power fiber descent for ANY `w : ZMod (l ^ a) → ℕ`:
if `l ≥ 3` is prime, `a ≥ 2`, `corr w` is `(ZMod (l ^ a))ˣ`-invariant, and `l ∣ ∑ x, w x`,
then `l` divides EVERY projected fiber mod `l ^ (a - 1)`! -/
theorem ramified_step {l a : ℕ} [NeZero (l ^ a)] (hl : l.Prime) (hl3 : 3 ≤ l) (ha : 2 ≤ a)
    (w : ZMod (l ^ a) → ℕ)
    (hinv : ∀ (u : (ZMod (l ^ a))ˣ) (d : ZMod (l ^ a)), corr w ((u : ZMod (l ^ a)) * d) = corr w d)
    (hdvd : l ∣ ∑ x : ZMod (l ^ a), w x) :
    let g := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a 1)) (ZMod (l ^ (a - 1)))
    ∀ z : ZMod (l ^ (a - 1)), l ∣ ∑ x ∈ (univ : Finset (ZMod (l ^ a))).filter (fun x => g x = z), w x := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero (l ^ (a - 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro g z
  let F : A l a := ∑ x : ZMod (l ^ a), AddMonoidAlgebra.single x (w x : ZMod l)
  have hrevF : rev l a F = ∑ x : ZMod (l ^ a), AddMonoidAlgebra.single (-x) (w x : ZMod l) := by
    dsimp [F]; rw [map_sum]
    exact sum_congr rfl fun x _ => rev_single x (w x : ZMod l)
  have hE_coeff : ∀ d : ZMod (l ^ a), (F * rev l a F).coeff d = (corr w d : ZMod l) := by
    intro d
    have hmul : F * rev l a F =
        ∑ q : ZMod (l ^ a) × ZMod (l ^ a),
          AddMonoidAlgebra.single (q.1 - q.2) ((w q.1 : ZMod l) * (w q.2 : ZMod l)) := by
      rw [hrevF]; dsimp [F]; rw [sum_mul]
      simp_rw [mul_sum, AddMonoidAlgebra.single_mul_single, ← sub_eq_add_neg]
      rw [Fintype.sum_prod_type]
    rw [hmul]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [← sum_filter]
    unfold corr
    push_cast
    rfl
  have hinvE : ∀ (u : (ZMod (l ^ a))ˣ) (d : ZMod (l ^ a)),
      (F * rev l a F).coeff ((u : ZMod (l ^ a)) * d) = (F * rev l a F).coeff d := by
    intro u d; rw [hE_coeff, hE_coeff, hinv u d]
  have hF_nil : F ^ (l ^ a) = 0 := by
    dsimp [F]
    rw [sum_pow_char_pow (p := l)]
    have hterm : ∀ x ∈ (univ : Finset (ZMod (l ^ a))),
        (AddMonoidAlgebra.single x (w x : ZMod l)) ^ (l ^ a) =
          AddMonoidAlgebra.single (0 : ZMod (l ^ a)) (w x : ZMod l) := by
      intro x _
      rw [single_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.pow_card_pow]
    rw [sum_congr rfl hterm]
    ext d
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h0
    · rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact hdvd
    · simp
  obtain ⟨b, hb⟩ := ramified_pow F hl3 ha hinvE hF_nil
  -- Project `A l a →+* A l (a - 1)` via `g`: sends `t ^ (l ^ (a - 1))` to `0`!
  let π : A l a →+* A l (a - 1) := mapDomainRingHom (ZMod l) g.toAddMonoidHom
  have hπ_t : π (t l a ^ (l ^ (a - 1))) = 0 := by
    rw [t, sub_pow_char_pow (p := l), Xpow, one_pow, map_sub, map_one,
      show π (AddMonoidAlgebra.single ((l ^ (a - 1) : ℕ) : ZMod (l ^ a)) (1 : ZMod l)) =
        AddMonoidAlgebra.single (g ((l ^ (a - 1) : ℕ) : ZMod (l ^ a))) (1 : ZMod l) from
        mapDomain_single]
    have hg0 : g ((l ^ (a - 1) : ℕ) : ZMod (l ^ a)) = 0 := by
      show ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a 1)) (ZMod (l ^ (a - 1)))
        ((l ^ (a - 1) : ℕ) : ZMod (l ^ a)) = 0
      rw [map_natCast, ZMod.natCast_self]
    rw [hg0, ← one_def, sub_self]
  have hπF : π F = 0 := by rw [hb, map_mul, hπ_t, zero_mul]
  have hcoeff := congrArg (fun Y : A l (a - 1) => Y.coeff z) hπF
  have hπF_eq : π F = ∑ x : ZMod (l ^ a), AddMonoidAlgebra.single (g x) (w x : ZMod l) := by
    dsimp [F, π]; rw [map_sum]
    exact sum_congr rfl fun x _ => mapDomain_single
  rw [hπF_eq] at hcoeff
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  rw [← sum_filter, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hcoeff
  exact hcoeff

private lemma castHom_units_surjective {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    (u : (ZMod M)ˣ) : ∃ v : (ZMod N)ˣ, ZMod.castHom hMN (ZMod M) (v : ZMod N) = (u : ZMod M) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hM0 : M ≠ 0 := NeZero.ne M
  let P := ∏ p ∈ M.primeFactors, p ^ (N.factorization p)
  let Q := ∏ p ∈ N.primeFactors \ M.primeFactors, p ^ (N.factorization p)
  have hsub : M.primeFactors ⊆ N.primeFactors := fun p hp => by
    rw [Nat.mem_primeFactors] at hp ⊢; exact ⟨hp.1, hp.2.1.trans hMN, hN0⟩
  have hPQ : P * Q = N := by
    dsimp [P, Q]; rw [mul_comm, Finset.prod_sdiff hsub]; exact Nat.prod_factorization_pow_eq_self hN0
  have hcop : P.Coprime Q := by
    dsimp [P, Q]; rw [Nat.coprime_prod_left_iff]; intro p hp; rw [Nat.coprime_prod_right_iff]; intro q hq
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hq_pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    have hne : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hq_pr).mpr hne).pow_left _).pow_right _
  have hMP : M ∣ P := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM0]
    dsimp [P]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
      Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hM0 hN0).mpr hMN p)
  have hP0 : P ≠ 0 := fun h => hN0 (by rw [← hPQ, h, zero_mul])
  have hQ0 : Q ≠ 0 := fun h => hN0 (by rw [← hPQ, h, mul_zero])
  have : NeZero P := ⟨hP0⟩
  have : NeZero Q := ⟨hQ0⟩
  have hu_cop_M : (u : ZMod M).val.Coprime M :=
    (ZMod.isUnit_iff_coprime (u : ZMod M).val M).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  have hu_cop_P : (u : ZMod M).val.Coprime P := by
    dsimp [P]; rw [Nat.coprime_prod_right_iff]; intro p hp
    exact (hu_cop_M.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  let eN : ZMod N ≃+* ZMod P × ZMod Q := (ZMod.ringEquivCongr hPQ.symm).trans (ZMod.chineseRemainder hcop)
  have ha0 : IsUnit (((u : ZMod M).val : ZMod P), (1 : ZMod Q)) :=
    Prod.isUnit_iff.mpr ⟨(ZMod.isUnit_iff_coprime _ P).mpr hu_cop_P, isUnit_one⟩
  have hv_unit : IsUnit (eN.symm (((u : ZMod M).val : ZMod P), (1 : ZMod Q))) :=
    ha0.map eN.symm.toRingHom
  obtain ⟨v, hv⟩ := hv_unit
  refine ⟨v, ?_⟩
  have hfP : ZMod.castHom (⟨Q, hPQ.symm⟩ : P ∣ N) (ZMod P) (v : ZMod N) = ((u : ZMod M).val : ZMod P) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨Q, hPQ.symm⟩ : P ∣ N) (ZMod P) z = (eN z).1 := by
      intro z; rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    rw [hcomp, hv, eN.apply_symm_apply]
  have hfac : ZMod.castHom hMN (ZMod M) (v : ZMod N) =
      ZMod.castHom hMP (ZMod M) (ZMod.castHom (⟨Q, hPQ.symm⟩ : P ∣ N) (ZMod P) (v : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfac, hfP, map_natCast, ZMod.natCast_zmod_val]

private lemma corr_proj_eq {l a : ℕ} [NeZero (l ^ a)] [NeZero (l ^ (a - 1))]
    (w : ZMod (l ^ a) → ℕ) :
    let g := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a 1)) (ZMod (l ^ (a - 1)))
    let w' : ZMod (l ^ (a - 1)) → ℕ := fun z => ∑ x ∈ univ.filter (fun x => g x = z), w x
    ∀ d : ZMod (l ^ (a - 1)),
      corr w' d = ∑ e ∈ univ.filter (fun e : ZMod (l ^ a) => g e = d), corr w e := by
  intro g w' d
  unfold corr
  have hL : ∑ z ∈ univ.filter (fun z : ZMod (l ^ (a - 1)) × ZMod (l ^ (a - 1)) => z.1 - z.2 = d),
      w' z.1 * w' z.2 =
      ∑ q ∈ univ.filter (fun q : ZMod (l ^ a) × ZMod (l ^ a) => g (q.1 - q.2) = d), w q.1 * w q.2 := by
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter fun q : ZMod (l ^ a) × ZMod (l ^ a) => g (q.1 - q.2) = d)
      (t := univ.filter fun z : ZMod (l ^ (a - 1)) × ZMod (l ^ (a - 1)) => z.1 - z.2 = d)
      (g := fun q : ZMod (l ^ a) × ZMod (l ^ a) => (g q.1, g q.2))
      (fun q hq => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [← map_sub]; exact (mem_filter.mp hq).2)]
    refine sum_congr rfl fun z hz => ?_
    have hzd : z.1 - z.2 = d := (mem_filter.mp hz).2
    have hfilt : ((univ.filter fun q : ZMod (l ^ a) × ZMod (l ^ a) => g (q.1 - q.2) = d).filter
        fun q => (g q.1, g q.2) = z) =
        (univ.filter fun x : ZMod (l ^ a) => g x = z.1) ×ˢ
        (univ.filter fun y : ZMod (l ^ a) => g y = z.2) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff, map_sub]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h.1, h.2, hzd], h⟩⟩
    rw [hfilt, sum_product]
    dsimp [w']
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by rw [mul_sum]
  have hR : ∑ e ∈ univ.filter (fun e : ZMod (l ^ a) => g e = d),
      ∑ q ∈ univ.filter (fun q : ZMod (l ^ a) × ZMod (l ^ a) => q.1 - q.2 = e), w q.1 * w q.2 =
      ∑ q ∈ univ.filter (fun q : ZMod (l ^ a) × ZMod (l ^ a) => g (q.1 - q.2) = d), w q.1 * w q.2 := by
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter fun q : ZMod (l ^ a) × ZMod (l ^ a) => g (q.1 - q.2) = d)
      (t := univ.filter fun e : ZMod (l ^ a) => g e = d)
      (g := fun q : ZMod (l ^ a) × ZMod (l ^ a) => q.1 - q.2)
      (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
    refine sum_congr rfl fun e he => ?_
    congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h, (mem_filter.mp he).2], h⟩, fun h => h.2⟩
  rw [hL, hR]

/-- Iterated prime-power fiber descent on an abstract weight function `w : ZMod (l ^ a) → ℕ`! -/
private lemma iterated_weight_dvd {l : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l) (m : ℕ) :
    ∀ (a s : ℕ) [NeZero (l ^ a)] (_ha : 2 ≤ a) (_hm_s : m ≤ s) (_hm_a : m < a) (w : ZMod (l ^ a) → ℕ),
      (∀ (u : (ZMod (l ^ a))ˣ) (d : ZMod (l ^ a)), corr w ((u : ZMod (l ^ a)) * d) = corr w d) →
      l ^ s ∣ ∑ x : ZMod (l ^ a), w x →
      let g := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a m)) (ZMod (l ^ (a - m)))
      ∀ z : ZMod (l ^ (a - m)), l ^ m ∣ ∑ x ∈ univ.filter (fun x : ZMod (l ^ a) => g x = z), w x := by
  induction m with
  | zero =>
    intro a s _ _ _ _ w _ _ _ z
    simp
  | succ m ih =>
    intro a s _ ha hm_s hm_a w hinv hs g z
    have : NeZero (l ^ (a - 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
    have : NeZero (l ^ (a - (m + 1))) := ⟨pow_ne_zero _ hl.ne_zero⟩
    let g1 := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a 1)) (ZMod (l ^ (a - 1)))
    let w1 : ZMod (l ^ (a - 1)) → ℕ := fun y => ∑ x ∈ univ.filter (fun x : ZMod (l ^ a) => g1 x = y), w x
    have hl_dvd_sum : l ∣ ∑ x : ZMod (l ^ a), w x :=
      (dvd_pow_self l (by omega : s ≠ 0)).trans hs
    have hstep : ∀ y : ZMod (l ^ (a - 1)), l ∣ w1 y :=
      ramified_step hl hl3 ha w hinv hl_dvd_sum
    by_cases hm0 : m = 0
    · subst hm0
      simpa only [zero_add, pow_one] using hstep z
    choose v hv using hstep
    have ha1 : 2 ≤ a - 1 := by omega
    have hsum_w1 : ∑ y : ZMod (l ^ (a - 1)), w1 y = ∑ x : ZMod (l ^ a), w x := by
      dsimp [w1]
      exact sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g1) (f := w) (fun _ _ => mem_univ _)
    have hsum_v : l ^ (s - 1) ∣ ∑ y : ZMod (l ^ (a - 1)), v y := by
      have h1 : l * (∑ y : ZMod (l ^ (a - 1)), v y) = ∑ x : ZMod (l ^ a), w x := by
        rw [Finset.mul_sum, ← hsum_w1]
        exact sum_congr rfl fun y _ => (hv y).symm
      have h2 : l * l ^ (s - 1) ∣ l * ∑ y : ZMod (l ^ (a - 1)), v y := by
        rw [h1, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact hs
      exact (Nat.mul_dvd_mul_iff_left hl.pos).mp h2
    have hinv_v : ∀ (u : (ZMod (l ^ (a - 1)))ˣ) (d : ZMod (l ^ (a - 1))),
        corr v ((u : ZMod (l ^ (a - 1))) * d) = corr v d := by
      intro u d
      have hcorr_w1 : ∀ d' : ZMod (l ^ (a - 1)), corr w1 d' = l ^ 2 * corr v d' := by
        intro d'; unfold corr; rw [Finset.mul_sum]
        exact sum_congr rfl fun q _ => by rw [hv q.1, hv q.2]; ring
      have hinv_w1 : corr w1 ((u : ZMod (l ^ (a - 1))) * d) = corr w1 d := by
        rw [corr_proj_eq w, corr_proj_eq w]
        obtain ⟨u', hu'⟩ := castHom_units_surjective (Nat.pow_dvd_pow l (Nat.sub_le a 1)) u
        change g1 (u' : ZMod (l ^ a)) = (u : ZMod (l ^ (a - 1))) at hu'
        have hu'inv : g1 (u'⁻¹ : (ZMod (l ^ a))ˣ) = (u⁻¹ : (ZMod (l ^ (a - 1)))ˣ) := by
          apply Units.eq_inv_of_mul_eq_one_left
          rw [← hu', ← map_mul, Units.mul_inv, map_one]
        refine sum_nbij' (fun e => (u'⁻¹ : (ZMod (l ^ a))ˣ) * e) (fun e => (u' : ZMod (l ^ a)) * e)
          ?_ ?_ ?_ ?_ ?_
        · intro e he; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [map_mul, hu'inv, (mem_filter.mp he).2, ← mul_assoc, Units.inv_mul, one_mul]
        · intro e he; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [map_mul, hu', (mem_filter.mp he).2]
        · intro e _; rw [← mul_assoc, Units.mul_inv, one_mul]
        · intro e _; rw [← mul_assoc, Units.inv_mul, one_mul]
        · intro e _; exact (hinv u'⁻¹ e).symm
      rw [hcorr_w1, hcorr_w1] at hinv_w1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos 2) hinv_w1
    have hsub_eq : a - 1 - m = a - (m + 1) := by omega
    have hih := ih (a - 1) (s - 1) ha1 (by omega) (by omega) v hinv_v hsum_v
    let eEq : ZMod (l ^ (a - 1 - m)) ≃+* ZMod (l ^ (a - (m + 1))) :=
      ZMod.ringEquivCongr (congrArg (l ^ ·) hsub_eq)
    let g2 := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le (a - 1) m)) (ZMod (l ^ (a - 1 - m)))
    let g2' := ZMod.castHom (Nat.pow_dvd_pow l (by omega : a - (m + 1) ≤ a - 1)) (ZMod (l ^ (a - (m + 1))))
    have hfac : ∀ x : ZMod (l ^ a), g x = g2' (g1 x) := by
      intro x
      show ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a (m + 1))) (ZMod (l ^ (a - (m + 1)))) x =
        ZMod.castHom (Nat.pow_dvd_pow l (by omega : a - (m + 1) ≤ a - 1)) (ZMod (l ^ (a - (m + 1))))
          (ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a 1)) (ZMod (l ^ (a - 1))) x)
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    have hfib_sum : ∑ x ∈ univ.filter (fun x : ZMod (l ^ a) => g x = z), w x =
        l * ∑ y ∈ univ.filter (fun y : ZMod (l ^ (a - 1)) => g2' y = z), v y := by
      rw [← sum_fiberwise_of_maps_to
        (s := univ.filter fun x : ZMod (l ^ a) => g x = z)
        (t := univ.filter fun y : ZMod (l ^ (a - 1)) => g2' y = z)
        (g := g1)
        (fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [← hfac x]; exact (mem_filter.mp hx).2⟩)]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hfilt : ((univ.filter fun x : ZMod (l ^ a) => g x = z).filter fun x => g1 x = y) =
          univ.filter fun x : ZMod (l ^ a) => g1 x = y := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [hfac x, h, (mem_filter.mp hy).2], h⟩⟩
      rw [hfilt]; exact hv y
    have hcast_eq : ∀ y : ZMod (l ^ (a - 1)), g2' y = z ↔ g2 y = eEq.symm z := by
      intro y
      have h1 : eEq (g2 y) = g2' y := by
        rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, map_natCast]
      constructor
      · intro h; rw [← h, ← h1, eEq.symm_apply_apply]
      · intro h; rw [← h1, h, eEq.apply_symm_apply]
    have hfilt2 : (univ.filter fun y : ZMod (l ^ (a - 1)) => g2' y = z) =
        univ.filter fun y : ZMod (l ^ (a - 1)) => g2 y = eEq.symm z := by
      ext y; simp only [mem_filter, mem_univ, true_and, hcast_eq]
    rw [hfib_sum, hfilt2, pow_succ']
    exact Nat.mul_dvd_mul_left l (hih (eEq.symm z))

/-- **Main Theorem 1 (`RamifiedPow.fiber_dvd`):**
For ANY odd prime `l ≥ 3`, `a ≥ 2`, `l ^ a ∣ N`, unit-orbit invariant `T : Finset (ZMod N)`
with `l ^ s ∣ T.card`, and any `m ≤ s` with `m < a`, EVERY fiber of `T` mod `l ^ (a - m)` has
cardinality divisible by `l ^ m`! -/
theorem fiber_dvd {N l a s m : ℕ} [NeZero N] (hl : l.Prime) (hl3 : 3 ≤ l) (ha : 2 ≤ a)
    (hlaN : l ^ a ∣ N) {T : Finset (ZMod N)}
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hs : l ^ s ∣ T.card) (hm_s : m ≤ s) (hm_a : m < a) :
    have : NeZero (l ^ (a - m)) := ⟨pow_ne_zero _ hl.ne_zero⟩
    let hdiv : l ^ (a - m) ∣ N := (Nat.pow_dvd_pow l (Nat.sub_le a m)).trans hlaN
    ∀ z : ZMod (l ^ (a - m)),
      l ^ m ∣ (T.filter fun x => ZMod.castHom hdiv (ZMod (l ^ (a - m))) x = z).card := by
  have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
  have : NeZero (l ^ (a - m)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro _ hdiv z
  let fa := ZMod.castHom hlaN (ZMod (l ^ a))
  let w : ZMod (l ^ a) → ℕ := fun y => (T.filter fun x => fa x = y).card
  have hsum : ∑ y : ZMod (l ^ a), w y = T.card :=
    (card_eq_sum_card_fiberwise (s := T) (t := univ) (f := fa) (fun _ _ => mem_univ _)).symm
  have hcorr : ∀ d : ZMod (l ^ a), corr w d = ((T ×ˢ T).filter fun q => fa (q.1 - q.2) = d).card := by
    intro d
    let A := (T ×ˢ T).filter fun q => fa (q.1 - q.2) = d
    let P := (univ : Finset (ZMod (l ^ a) × ZMod (l ^ a))).filter fun q => q.1 - q.2 = d
    change ∑ q ∈ P, w q.1 * w q.2 = A.card
    rw [card_eq_sum_card_fiberwise (f := fun q : ZMod N × ZMod N => (fa q.1, fa q.2)) (t := P)
      (fun q hq => mem_filter.mpr ⟨mem_univ _, by rw [← map_sub]; exact (mem_filter.mp hq).2⟩)]
    refine sum_congr rfl fun q hq => ?_
    have hqd : q.1 - q.2 = d := (mem_filter.mp hq).2
    have hfilt : (A.filter fun xy => (fa xy.1, fa xy.2) = q) =
        (T.filter fun x => fa x = q.1) ×ˢ (T.filter fun y => fa y = q.2) := by
      ext ⟨x, y⟩; simp only [A, mem_filter, mem_product, map_sub, Prod.ext_iff]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.2.1⟩, ⟨h.1.1.2, h.2.2⟩⟩,
        fun h => ⟨⟨⟨h.1.1, h.2.1⟩, by rw [h.1.2, h.2.2, hqd]⟩, h.1.2, h.2.2⟩⟩
    rw [hfilt, card_product]
  have hinv : ∀ (u : (ZMod (l ^ a))ˣ) (d : ZMod (l ^ a)),
      corr w ((u : ZMod (l ^ a)) * d) = corr w d := by
    intro u d
    rw [hcorr, hcorr]
    have hfib : ∀ e : ZMod (l ^ a),
        ∑ y ∈ univ.filter (fun y : ZMod N => fa y = e), nu T y =
          ((T ×ˢ T).filter fun q => fa (q.1 - q.2) = e).card := by
      intro e; symm
      rw [card_eq_sum_card_fiberwise (f := fun q : ZMod N × ZMod N => q.1 - q.2)
        (t := univ.filter fun y : ZMod N => fa y = e)
        (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
      refine sum_congr rfl fun y hy => ?_
      unfold nu; congr 1; ext q; simp only [mem_filter]
      have hye := (mem_filter.mp hy).2
      exact ⟨fun h => ⟨h.1.1, h.2.symm⟩, fun h => ⟨⟨h.1, h.2 ▸ hye⟩, h.2.symm⟩⟩
    rw [← hfib, ← hfib]
    obtain ⟨v, hv⟩ := castHom_units_surjective hlaN u
    change fa (v : ZMod N) = (u : ZMod (l ^ a)) at hv
    have hvinv : fa (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod (l ^ a))ˣ) := by
      apply Units.eq_inv_of_mul_eq_one_left; rw [← hv, ← map_mul, Units.mul_inv, map_one]
    refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
    · intro y hy; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_mul, hvinv, (mem_filter.mp hy).2, ← mul_assoc, Units.inv_mul, one_mul]
    · intro y hy; exact mem_filter.mpr ⟨mem_univ _, by rw [map_mul, hv, (mem_filter.mp hy).2]⟩
    · intro y _; rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro y _; rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro y _; exact (horb v⁻¹ y).symm
  have hmain := iterated_weight_dvd hl hl3 m a s ha hm_s hm_a w hinv (hsum.symm ▸ hs) z
  let g := ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a m)) (ZMod (l ^ (a - m)))
  have hfac : ∀ x : ZMod N, ZMod.castHom hdiv (ZMod (l ^ (a - m))) x = g (fa x) := by
    intro x
    show ZMod.castHom hdiv (ZMod (l ^ (a - m))) x =
      ZMod.castHom (Nat.pow_dvd_pow l (Nat.sub_le a m)) (ZMod (l ^ (a - m)))
        (ZMod.castHom hlaN (ZMod (l ^ a)) x)
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  have hcard : (T.filter fun x => ZMod.castHom hdiv (ZMod (l ^ (a - m))) x = z).card =
      ∑ y ∈ univ.filter (fun y : ZMod (l ^ a) => g y = z), w y := by
    rw [card_eq_sum_card_fiberwise (f := fa)
      (t := univ.filter fun y : ZMod (l ^ a) => g y = z)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [← hfac x]; exact (mem_filter.mp hx).2⟩)]
    refine sum_congr rfl fun y hy => ?_
    change ((T.filter fun x => ZMod.castHom hdiv (ZMod (l ^ (a - m))) x = z).filter fun x => fa x = y).card =
      (T.filter fun x => fa x = y).card
    congr 1; ext x; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [hfac x, h.2, (mem_filter.mp hy).2]⟩, h.2⟩⟩
  rw [hcard]
  exact hmain

/-- Helper: relating coprime difference counts across two prime powers `l ^ b ∣ l ^ a ∣ N`! -/
private lemma proj_unit_scale {N l a b : ℕ} [NeZero N] (hl : l.Prime) (hb : 1 ≤ b) (hba : b ≤ a)
    (hlaN : l ^ a ∣ N) {T : Finset (ZMod N)}
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y) :
    have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
    have : NeZero (l ^ b) := ⟨pow_ne_zero b hl.ne_zero⟩
    let hlbN : l ^ b ∣ N := (Nat.pow_dvd_pow l hba).trans hlaN
    ((T ×ˢ T).filter fun z => ZMod.castHom hlbN (ZMod (l ^ b)) (z.1 - z.2) = 1).card =
      l ^ (a - b) * ((T ×ˢ T).filter fun z => ZMod.castHom hlaN (ZMod (l ^ a)) (z.1 - z.2) = 1).card := by
  have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
  have : NeZero (l ^ b) := ⟨pow_ne_zero b hl.ne_zero⟩
  intro _ _ hlbN
  have hcop_card : ∀ (M : ℕ) [NeZero M] (hMN : M ∣ N),
      ((T ×ˢ T).filter fun q => (q.1 - q.2).val.Coprime M).card =
        M.totient * ((T ×ˢ T).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
    intro M _ hMN
    let g := ZMod.castHom hMN (ZMod M)
    have hcop_iff : ∀ z : ZMod N, z.val.Coprime M ↔ IsUnit (g z) := by
      intro z; rw [← ZMod.isUnit_iff_coprime, ← map_natCast g, ZMod.natCast_zmod_val]
    have hunit : ∀ u : (ZMod M)ˣ,
        ((T ×ˢ T).filter fun q => g (q.1 - q.2) = (u : ZMod M)).card =
          ((T ×ˢ T).filter fun q => g (q.1 - q.2) = 1).card := by
      intro u
      have hfib : ∀ d : ZMod M, ∑ y ∈ univ.filter (fun y : ZMod N => g y = d), nu T y =
          ((T ×ˢ T).filter fun q => g (q.1 - q.2) = d).card := by
        intro d; symm
        rw [card_eq_sum_card_fiberwise (f := fun q : ZMod N × ZMod N => q.1 - q.2)
          (t := univ.filter fun y : ZMod N => g y = d)
          (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
        refine sum_congr rfl fun y hy => ?_
        unfold nu; congr 1; ext q; simp only [mem_filter]
        have hyd := (mem_filter.mp hy).2
        exact ⟨fun h => ⟨h.1.1, h.2.symm⟩, fun h => ⟨⟨h.1, h.2 ▸ hyd⟩, h.2.symm⟩⟩
      rw [← hfib, ← hfib]
      obtain ⟨v, hv⟩ := castHom_units_surjective hMN u
      change g (v : ZMod N) = (u : ZMod M) at hv
      have hvinv : g (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod M)ˣ) := by
        apply Units.eq_inv_of_mul_eq_one_left; rw [← hv, ← map_mul, Units.mul_inv, map_one]
      refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
      · intro y hy; exact mem_filter.mpr ⟨mem_univ _, by rw [map_mul, hvinv, (mem_filter.mp hy).2, Units.inv_mul]⟩
      · intro y hy; exact mem_filter.mpr ⟨mem_univ _, by rw [map_mul, hv, (mem_filter.mp hy).2, mul_one]⟩
      · intro y _; rw [← mul_assoc, Units.mul_inv, one_mul]
      · intro y _; rw [← mul_assoc, Units.inv_mul, one_mul]
      · intro y _; exact (horb v⁻¹ y).symm
    rw [card_eq_sum_card_fiberwise (f := fun q : ZMod N × ZMod N => g (q.1 - q.2))
      (t := (univ : Finset (ZMod M)ˣ).image (fun u : (ZMod M)ˣ => (u : ZMod M)))
      (fun q hq => by obtain ⟨u, hu⟩ := (hcop_iff _).mp (mem_filter.mp hq).2; exact mem_image.mpr ⟨u, mem_univ _, hu⟩)]
    rw [sum_image (fun _ _ _ _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ),
        (((T ×ˢ T).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q => g (q.1 - q.2) = (u : ZMod M)).card =
          ((T ×ˢ T).filter fun q => g (q.1 - q.2) = 1).card := by
      intro u _
      have hfilt : (((T ×ˢ T).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q => g (q.1 - q.2) = (u : ZMod M)) =
          ((T ×ˢ T).filter fun q => g (q.1 - q.2) = (u : ZMod M)) := by
        ext q; simp only [mem_filter, hcop_iff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ u.isUnit⟩, h.2⟩⟩
      rw [hfilt, hunit u]
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  have hsame : ((T ×ˢ T).filter fun q => (q.1 - q.2).val.Coprime (l ^ b)).card =
      ((T ×ˢ T).filter fun q => (q.1 - q.2).val.Coprime (l ^ a)).card := by
    congr 1; ext q; simp only [mem_filter]
    constructor
    · intro h; refine ⟨h.1, ?_⟩
      exact (h.2.coprime_dvd_right (dvd_pow_self l (by omega : b ≠ 0))).pow_right a
    · intro h; exact ⟨h.1, h.2.coprime_dvd_right (Nat.pow_dvd_pow l hba)⟩
  rw [hcop_card (l ^ b) hlbN, hcop_card (l ^ a) hlaN,
    Nat.totient_prime_pow hl (by omega), Nat.totient_prime_pow hl (by omega)] at hsame
  have hpow : l ^ (a - 1) = l ^ (b - 1) * l ^ (a - b) := by rw [← pow_add]; congr 1; omega
  rw [hpow] at hsame
  have hfac_pos : 0 < l ^ (b - 1) * (l - 1) :=
    Nat.mul_pos (pow_pos hl.pos _) (Nat.sub_pos_of_lt hl.one_lt)
  exact Nat.eq_of_mul_eq_mul_left hfac_pos (by linarith only [hsame])

/-- **Main Theorem 2 (`RamifiedPow.unit_diff_dvd`):**
For ANY odd prime `l ≥ 3`, `a ≥ 2`, `l ^ a ∣ N`, unit-orbit invariant `T : Finset (ZMod N)`
with `l ^ s ∣ T.card`, and any `m ≤ s` with `m < a`, `l ^ m` divides the unit difference count
`D_{l^a}(T) = |{(x, y) ∈ T × T | x - y ≡ 1 mod l^a}|`! -/
theorem unit_diff_dvd {N l a s m : ℕ} [NeZero N] (hl : l.Prime) (hl3 : 3 ≤ l) (ha : 2 ≤ a)
    (hlaN : l ^ a ∣ N) {T : Finset (ZMod N)}
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hs : l ^ s ∣ T.card) (hm_s : m ≤ s) (hm_a : m < a) :
    have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
    l ^ m ∣ ((T ×ˢ T).filter fun z => ZMod.castHom hlaN (ZMod (l ^ a)) (z.1 - z.2) = 1).card := by
  have : NeZero (l ^ a) := ⟨pow_ne_zero a hl.ne_zero⟩
  have : NeZero (l ^ (a - m)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro _
  let hdiv : l ^ (a - m) ∣ N := (Nat.pow_dvd_pow l (Nat.sub_le a m)).trans hlaN
  let g := ZMod.castHom hdiv (ZMod (l ^ (a - m)))
  have hfib := fiber_dvd hl hl3 ha hlaN horb hs hm_s hm_a
  have hcorr_dvd : l ^ m * l ^ m ∣ ((T ×ˢ T).filter fun z => g (z.1 - z.2) = 1).card := by
    let A := (T ×ˢ T).filter fun z => g (z.1 - z.2) = 1
    let P := (univ : Finset (ZMod (l ^ (a - m)) × ZMod (l ^ (a - m)))).filter fun q => q.1 - q.2 = 1
    change l ^ m * l ^ m ∣ A.card
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => (g z.1, g z.2)) (t := P)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, by rw [← map_sub]; exact (mem_filter.mp hz).2⟩)]
    refine dvd_sum fun q hq => ?_
    have hq1 : q.1 - q.2 = 1 := (mem_filter.mp hq).2
    have hfilt : (A.filter fun z => (g z.1, g z.2) = q) =
        (T.filter fun x => g x = q.1) ×ˢ (T.filter fun y => g y = q.2) := by
      ext ⟨x, y⟩; simp only [A, mem_filter, mem_product, map_sub, Prod.ext_iff]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.2.1⟩, ⟨h.1.1.2, h.2.2⟩⟩,
        fun h => ⟨⟨⟨h.1.1, h.2.1⟩, by rw [h.1.2, h.2.2, hq1]⟩, h.1.2, h.2.2⟩⟩
    rw [hfilt, card_product]
    exact Nat.mul_dvd_mul (hfib q.1) (hfib q.2)
  have hscale := proj_unit_scale hl (by omega : 1 ≤ a - m) (Nat.sub_le a m) hlaN horb
  rw [show a - (a - m) = m by omega] at hscale
  change ((T ×ˢ T).filter fun z => g (z.1 - z.2) = 1).card =
    l ^ m * ((T ×ˢ T).filter fun z => ZMod.castHom hlaN (ZMod (l ^ a)) (z.1 - z.2) = 1).card at hscale
  rw [hscale] at hcorr_dvd
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hl.pos m)).mp hcorr_dvd

end FiberDescent

end RamifiedPow

open Finset OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 in
theorem prime_axis : ∀ (N p a m : ℕ) [NeZero N], p.Prime → 2<p → 2≤a → m<a →
    ∀ d : p^a∣N, ∀ T : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu T (↑u*z)=nu T z) → p^m∣T.card →
    p^m∣((T ×ˢ T).filter fun z => ZMod.castHom d (ZMod (p^a)) (z.1-z.2)=1).card := by
  intro N p a m _ hp op ha hm d T inv dv
  exact RamifiedPow.unit_diff_dvd hp op ha d inv dv le_rfl hm

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := prime_axis
