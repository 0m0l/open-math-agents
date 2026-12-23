import OMAStatements.S_mo_208976
import Mathlib
-- Credit: @pankajarm
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_208976.Pf
open OMA.S_mo_208976

def cC (z : Cpx) : ℂ := ⟨z.re, z.im⟩

lemma absSq_eq (z : Cpx) : Cpx.absSq z = ‖cC z‖ * ‖cC z‖ := by
  rw [← sq, Complex.sq_norm, Complex.normSq_apply]; rfl

lemma absSq_le_iff {z : Cpx} {M : ℝ} (hM : 0 ≤ M) : Cpx.absSq z ≤ M * M ↔ ‖cC z‖ ≤ M := by
  rw [absSq_eq]; exact (mul_self_le_mul_self_iff (norm_nonneg (cC z)) hM).symm

lemma cC_add (z w : Cpx) : cC (Cpx.add z w) = cC z + cC w := by
  apply Complex.ext <;> simp [cC, Cpx.add]

lemma cC_neg (z : Cpx) : cC (Cpx.neg z) = - cC z := by
  apply Complex.ext <;> simp [cC, Cpx.neg]

lemma cC_mul (z w : Cpx) : cC (Cpx.mul z w) = cC z * cC w := by
  apply Complex.ext <;> simp [cC, Cpx.mul]

lemma cC_conj (z : Cpx) : cC (Cpx.conj z) = (starRingEnd ℂ) (cC z) := by
  apply Complex.ext <;> simp [cC, Cpx.conj]

lemma cC_inj {z w : Cpx} (h : cC z = cC w) : z = w := by
  cases z; cases w; simp only [cC, Complex.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl

lemma tri {z p m : Cpx} (h : z = Cpx.add p (Cpx.neg m)) : ‖cC z‖ ≤ ‖cC p‖ + ‖cC m‖ := by
  rw [h, cC_add, cC_neg]
  calc ‖cC p + -cC m‖ ≤ ‖cC p‖ + ‖-cC m‖ := norm_add_le _ _
    _ = ‖cC p‖ + ‖cC m‖ := by rw [norm_neg]

lemma sub_iff {A : CStarAlgebra} {B : A.Carrier → Prop} {f : A.Carrier → Cpx} {N : ℝ} :
    HasSubNorm A B f N ↔ 0 ≤ N ∧ (∀ x, B x → A.norm x ≤ 1 → ‖cC (f x)‖ ≤ N) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ x, B x → A.norm x ≤ 1 → ‖cC (f x)‖ ≤ M) → N ≤ M) := by
  unfold HasSubNorm
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun x hx hn => (absSq_le_iff h0).1 (h1 x hx hn),
      fun M hM h => h2 M hM (fun x hx hn => (absSq_le_iff hM).2 (h x hx hn))⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun x hx hn => (absSq_le_iff h0).2 (h1 x hx hn),
      fun M hM h => h2 M hM (fun x hx hn => (absSq_le_iff hM).1 (h x hx hn))⟩

lemma hasNorm_iff {A : CStarAlgebra} {f : A.Carrier → Cpx} {N : ℝ} :
    HasNorm A f N ↔ HasSubNorm A (fun _ => True) f N := by
  simp [HasNorm, HasSubNorm]

lemma sub_unique {A : CStarAlgebra} {B : A.Carrier → Prop} {f : A.Carrier → Cpx} {N N' : ℝ}
    (h1 : HasSubNorm A B f N) (h2 : HasSubNorm A B f N') : N = N' := by
  rw [sub_iff] at h1 h2
  exact le_antisymm (h1.2.2 N' h2.1 h2.2.1) (h2.2.2 N h1.1 h1.2.1)

lemma sub_mono {A : CStarAlgebra} {B B' : A.Carrier → Prop} {f : A.Carrier → Cpx} {N N' : ℝ}
    (hBB : ∀ x, B x → B' x) (h1 : HasSubNorm A B f N) (h2 : HasSubNorm A B' f N') : N ≤ N' := by
  rw [sub_iff] at h1 h2
  exact h1.2.2 N' h2.1 (fun x hx hn => h2.2.1 x (hBB x hx) hn)

lemma sub_exists {A : CStarAlgebra} (B : A.Carrier → Prop) (f : A.Carrier → Cpx)
    (hz : B A.zero) {K : ℝ} (hK : ∀ x, B x → A.norm x ≤ 1 → ‖cC (f x)‖ ≤ K) :
    ∃ N, N ≤ K ∧ HasSubNorm A B f N := by
  set S : Set ℝ := {r | ∃ x, B x ∧ A.norm x ≤ 1 ∧ r = ‖cC (f x)‖} with hS
  have hne : S.Nonempty := ⟨_, A.zero, hz, by rw [A.norm_zero]; norm_num, rfl⟩
  have hbdd : BddAbove S := ⟨K, by rintro r ⟨x, hx, hn, rfl⟩; exact hK x hx hn⟩
  refine ⟨sSup S, csSup_le hne (by rintro r ⟨x, hx, hn, rfl⟩; exact hK x hx hn), ?_⟩
  rw [sub_iff]
  refine ⟨?_, fun x hx hn => le_csSup hbdd ⟨x, hx, hn, rfl⟩,
    fun M _ h => csSup_le hne (by rintro r ⟨x, hx, hn, rfl⟩; exact h x hx hn)⟩
  obtain ⟨r, hr⟩ := hne
  have : 0 ≤ r := by obtain ⟨x, _, _, rfl⟩ := hr; exact norm_nonneg _
  exact le_trans this (le_csSup hbdd hr)

lemma restrict {A : CStarAlgebra} {B B' : A.Carrier → Prop} {φ p m : A.Carrier → Cpx}
    {N N3 Np Nm : ℝ}
    (hBB : ∀ x, B x → B' x) (hz : B A.zero) (hB : HasSubNorm A B φ N)
    (hB' : HasSubNorm A B' φ N)
    (hD : IsJordanDecompOn A B' φ p m N3 Np Nm) :
    ∃ Np' Nm', IsJordanDecompOn A B φ p m N Np' Nm' := by
  obtain ⟨hpl, hml, hpp, hmp, hdec, hN3, hNp, hNm, hsum⟩ := hD
  have e3 : N3 = N := sub_unique hN3 hB'
  rw [sub_iff] at hNp hNm
  obtain ⟨Np', hle1, hp'⟩ := sub_exists B p hz (K := Np) (fun x hx hn => hNp.2.1 x (hBB x hx) hn)
  obtain ⟨Nm', hle2, hm'⟩ := sub_exists B m hz (K := Nm) (fun x hx hn => hNm.2.1 x (hBB x hx) hn)
  have hp2 := sub_iff.1 hp'
  have hm2 := sub_iff.1 hm'
  have hB2 := sub_iff.1 hB
  refine ⟨Np', Nm', ⟨fun x y hx hy => hpl.1 x y (hBB x hx) (hBB y hy),
    fun c x hx => hpl.2 c x (hBB x hx)⟩, ⟨fun x y hx hy => hml.1 x y (hBB x hx) (hBB y hy),
    fun c x hx => hml.2 c x (hBB x hx)⟩, fun x hx => hpp x (hBB x hx),
    fun x hx => hmp x (hBB x hx), fun x hx => hdec x (hBB x hx), hB, hp', hm', ?_⟩
  apply le_antisymm
  · apply hB2.2.2 _ (add_nonneg hp2.1 hm2.1)
    intro x hx hn
    calc ‖cC (φ x)‖ ≤ ‖cC (p x)‖ + ‖cC (m x)‖ := tri (hdec x (hBB x hx))
      _ ≤ Np' + Nm' := add_le_add (hp2.2.1 x hx hn) (hm2.2.1 x hx hn)
  · linarith

lemma on_of_glob {A : CStarAlgebra} {φ p m : A.Carrier → Cpx} {N Np Nm : ℝ}
    (h : IsJordanDecomp A φ p m N Np Nm) :
    IsJordanDecompOn A (fun _ => True) φ p m N Np Nm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨fun x y _ _ => h1.1 x y, fun c x _ => h1.2 c x⟩,
    ⟨fun x y _ _ => h2.1 x y, fun c x _ => h2.2 c x⟩, fun x _ => h3 x, fun x _ => h4 x,
    fun x _ => h5 x, hasNorm_iff.1 h6, hasNorm_iff.1 h7, hasNorm_iff.1 h8, h9⟩

lemma glob_of_on {A : CStarAlgebra} {φ p m : A.Carrier → Cpx} {N Np Nm : ℝ}
    (h : IsJordanDecompOn A (fun _ => True) φ p m N Np Nm) :
    IsJordanDecomp A φ p m N Np Nm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨fun x y => h1.1 x y trivial trivial, fun c x => h1.2 c x trivial⟩,
    ⟨fun x y => h2.1 x y trivial trivial, fun c x => h2.2 c x trivial⟩, fun x => h3 x trivial,
    fun x => h4 x trivial, fun x => h5 x trivial, hasNorm_iff.2 h6, hasNorm_iff.2 h7,
    hasNorm_iff.2 h8, h9⟩

section
variable (S : SeparableJordanSystem)

def Good (B : S.A.Carrier → Prop) : Prop := S.InFamily B ∧ HasSubNorm S.A B S.φ S.N

lemma phi_bound (x : S.A.Carrier) (hn : S.A.norm x ≤ 1) : ‖cC (S.φ x)‖ ≤ S.N :=
  (sub_iff.1 (hasNorm_iff.1 S.φ_norm)).2.1 x trivial hn

lemma good_of_sup {B1 B3 : S.A.Carrier → Prop} (h1 : Good S B1) (h3 : S.InFamily B3)
    (hsub : ∀ x, B1 x → B3 x) : Good S B3 := by
  obtain ⟨N3, hle, h⟩ := sub_exists B3 S.φ ((S.family_subalg B3 h3).1) (K := S.N)
    (fun x _ hn => phi_bound S x hn)
  have h4 : S.N ≤ N3 := sub_mono hsub h1.2 h
  have h5 : N3 = S.N := le_antisymm hle h4
  exact ⟨h3, h5 ▸ h⟩

lemma good_dir {B1 B2 : S.A.Carrier → Prop} (h1 : Good S B1) (h2 : Good S B2) :
    ∃ B3, Good S B3 ∧ (∀ x, B1 x → B3 x) ∧ (∀ x, B2 x → B3 x) := by
  obtain ⟨B3, h3, s1, s2⟩ := S.family_directed B1 B2 h1.1 h2.1
  exact ⟨B3, good_of_sup S h1 h3 s1, s1, s2⟩

lemma agree {B B' : S.A.Carrier → Prop} (hB : Good S B) (hB' : Good S B')
    {p m p' m' : S.A.Carrier → Cpx} {NB Np Nm NB' Np' Nm' : ℝ}
    (hD : IsJordanDecompOn S.A B S.φ p m NB Np Nm)
    (hD' : IsJordanDecompOn S.A B' S.φ p' m' NB' Np' Nm') (x : S.A.Carrier) (hx : B x)
    (hx' : B' x) : p x = p' x ∧ m x = m' x := by
  obtain ⟨B3, hB3, h13, h23⟩ := good_dir S hB hB'
  obtain ⟨p3, m3, N3, Np3, Nm3, hD3⟩ := S.sep_exists B3 hB3.1
  have hNB : NB = S.N := sub_unique hD.2.2.2.2.2.1 hB.2
  have hNB' : NB' = S.N := sub_unique hD'.2.2.2.2.2.1 hB'.2
  subst hNB hNB'
  obtain ⟨a, b, hR⟩ := restrict h13 (S.family_subalg B hB.1).1 hB.2 hB3.2 hD3
  obtain ⟨a', b', hR'⟩ := restrict h23 (S.family_subalg B' hB'.1).1 hB'.2 hB3.2 hD3
  have u1 := S.sep_unique B hB.1 p m p3 m3 S.N Np Nm a b hD hR x hx
  have u2 := S.sep_unique B' hB'.1 p' m' p3 m3 S.N Np' Nm' a' b' hD' hR' x hx'
  exact ⟨u1.1.trans u2.1.symm, u1.2.trans u2.2.symm⟩

lemma loc (x : S.A.Carrier) : ∃ B, Good S B ∧ B x ∧ ∃ p m : S.A.Carrier → Cpx,
    ∃ NB Np Nm : ℝ, IsJordanDecompOn S.A B S.φ p m NB Np Nm := by
  obtain ⟨B, hB, hx, hN⟩ := S.family_cover_norm x
  exact ⟨B, ⟨hB, hN⟩, hx, S.sep_exists B hB⟩

lemma dec_bound {B : S.A.Carrier → Prop} (hB : Good S B) {p m : S.A.Carrier → Cpx}
    {NB Np Nm : ℝ} (hD : IsJordanDecompOn S.A B S.φ p m NB Np Nm) (x y : S.A.Carrier)
    (hx : B x) (hy : B y) (hnx : S.A.norm x ≤ 1) (hny : S.A.norm y ≤ 1) :
    ‖cC (p x)‖ + ‖cC (m y)‖ ≤ S.N := by
  obtain ⟨_, _, _, _, _, hN, hNp, hNm, hsum⟩ := hD
  have e : NB = S.N := sub_unique hN hB.2
  have a1 := (sub_iff.1 hNp).2.1 x hx hnx
  have a2 := (sub_iff.1 hNm).2.1 y hy hny
  linarith

theorem part1 : ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
          IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
          (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
        (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
          ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
            IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
            ∀ x, B x → ψp x = φp x ∧ ψm x = φm x) := by
  choose Bx hG hx p m NB Np Nm hD using loc S
  set φp : S.A.Carrier → Cpx := fun x => p x x with hφp
  set φm : S.A.Carrier → Cpx := fun x => m x x with hφm
  have hkey : ∀ (B : S.A.Carrier → Prop), Good S B → ∀ (q r : S.A.Carrier → Cpx) (a b c : ℝ),
      IsJordanDecompOn S.A B S.φ q r a b c → ∀ x, B x → q x = φp x ∧ r x = φm x :=
    fun B hB q r a b c hDB x hxB => agree S hB (hG x) hDB (hD x) x hxB (hx x)
  have hzero := (S.family_subalg _ (hG S.A.zero).1).1
  -- pair lemma
  have hpair : ∀ x y, ∃ B, Good S B ∧ B x ∧ B y ∧ ∃ q r : S.A.Carrier → Cpx,
      ∃ a b c : ℝ, IsJordanDecompOn S.A B S.φ q r a b c := by
    intro x y
    obtain ⟨B3, hB3, s1, s2⟩ := good_dir S (hG x) (hG y)
    exact ⟨B3, hB3, s1 x (hx x), s2 y (hx y), S.sep_exists B3 hB3.1⟩
  have hlin : IsLinear S.A φp ∧ IsLinear S.A φm := by
    refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ⟨fun x y => ?_, fun c x => ?_⟩⟩
    · obtain ⟨B, hB, hxB, hyB, q, r, a, b, c, hDB⟩ := hpair x y
      have hs := (S.family_subalg B hB.1).2.1 x y hxB hyB
      rw [← (hkey B hB q r a b c hDB _ hs).1, ← (hkey B hB q r a b c hDB _ hxB).1,
        ← (hkey B hB q r a b c hDB _ hyB).1]
      exact hDB.1.1 x y hxB hyB
    · have hs := (S.family_subalg _ (hG x).1).2.2.1 c x (hx x)
      rw [← (hkey _ (hG x) _ _ _ _ _ (hD x) _ hs).1]
      exact (hD x).1.2 c x (hx x)
    · obtain ⟨B, hB, hxB, hyB, q, r, a, b, c, hDB⟩ := hpair x y
      have hs := (S.family_subalg B hB.1).2.1 x y hxB hyB
      rw [← (hkey B hB q r a b c hDB _ hs).2, ← (hkey B hB q r a b c hDB _ hxB).2,
        ← (hkey B hB q r a b c hDB _ hyB).2]
      exact hDB.2.1.1 x y hxB hyB
    · have hs := (S.family_subalg _ (hG x).1).2.2.1 c x (hx x)
      rw [← (hkey _ (hG x) _ _ _ _ _ (hD x) _ hs).2]
      exact (hD x).2.1.2 c x (hx x)
  have hpos : IsPositive S.A φp ∧ IsPositive S.A φm := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have hsub := S.family_subalg _ (hG x).1
      have hs := hsub.2.2.2.1 _ _ (hsub.2.2.2.2 x (hx x)) (hx x)
      rw [← (hkey _ (hG x) _ _ _ _ _ (hD x) _ hs).1]
      exact (hD x).2.2.1 x (hx x)
    · have hsub := S.family_subalg _ (hG x).1
      have hs := hsub.2.2.2.1 _ _ (hsub.2.2.2.2 x (hx x)) (hx x)
      rw [← (hkey _ (hG x) _ _ _ _ _ (hD x) _ hs).2]
      exact (hD x).2.2.2.1 x (hx x)
  have hdec : ∀ x, S.φ x = Cpx.add (φp x) (Cpx.neg (φm x)) :=
    fun x => (hD x).2.2.2.2.1 x (hx x)
  -- pair bound
  have hpb : ∀ x y, S.A.norm x ≤ 1 → S.A.norm y ≤ 1 → ‖cC (φp x)‖ + ‖cC (φm y)‖ ≤ S.N := by
    intro x y hnx hny
    obtain ⟨B, hB, hxB, hyB, q, r, a, b, c, hDB⟩ := hpair x y
    rw [← (hkey B hB q r a b c hDB _ hxB).1, ← (hkey B hB q r a b c hDB _ hyB).2]
    exact dec_bound S hB hDB x y hxB hyB hnx hny
  obtain ⟨Np0, -, hNp0⟩ := sub_exists (fun _ => True) φp trivial (K := S.N)
    (fun x _ hn => by have := hpb x x hn hn; have := norm_nonneg (cC (φm x)); linarith)
  obtain ⟨Nm0, -, hNm0⟩ := sub_exists (fun _ => True) φm trivial (K := S.N)
    (fun x _ hn => by have := hpb x x hn hn; have := norm_nonneg (cC (φp x)); linarith)
  have hp2 := sub_iff.1 hNp0
  have hm2 := sub_iff.1 hNm0
  have hphi := sub_iff.1 (hasNorm_iff.1 S.φ_norm)
  have hzn : S.A.norm S.A.zero ≤ 1 := by rw [S.A.norm_zero]; norm_num
  have hA : ∀ x, S.A.norm x ≤ 1 → Nm0 ≤ S.N - ‖cC (φp x)‖ := by
    intro x hn
    apply hm2.2.2 _ (by have := hpb x x hn hn; have := norm_nonneg (cC (φm x)); linarith)
    intro y _ hny
    have := hpb x y hn hny; linarith
  have hB1 : Np0 ≤ S.N - Nm0 := by
    apply hp2.2.2 _ (by have := hA _ hzn; have := norm_nonneg (cC (φp S.A.zero)); linarith)
    intro x _ hn
    have := hA x hn; linarith
  have hB2 : S.N ≤ Np0 + Nm0 := by
    apply hphi.2.2 _ (add_nonneg hp2.1 hm2.1)
    intro x _ hn
    calc ‖cC (S.φ x)‖ ≤ ‖cC (φp x)‖ + ‖cC (φm x)‖ := tri (hdec x)
      _ ≤ Np0 + Nm0 := add_le_add (hp2.2.1 x trivial hn) (hm2.2.1 x trivial hn)
  have hglob : IsJordanDecomp S.A S.φ φp φm S.N Np0 Nm0 :=
    ⟨hlin.1, hlin.2, hpos.1, hpos.2, hdec, S.φ_norm, hasNorm_iff.2 hNp0, hasNorm_iff.2 hNm0,
      by linarith⟩
  refine ⟨φp, φm, Np0, Nm0, hglob, ?_, ?_⟩
  · intro ψp ψm Mp Mm hψ
    have hψon := on_of_glob hψ
    have hall : ∀ x, ψp x = φp x ∧ ψm x = φm x := by
      intro x
      obtain ⟨a, b, hR⟩ := restrict (fun _ _ => trivial) (S.family_subalg _ (hG x).1).1
        (hG x).2 (hasNorm_iff.1 S.φ_norm) hψon
      exact hkey _ (hG x) _ _ _ _ _ hR x (hx x)
    have e1 : ψp = φp := funext fun x => (hall x).1
    have e2 : ψm = φm := funext fun x => (hall x).2
    refine ⟨hall, ?_, ?_⟩
    · have h7 := hψ.2.2.2.2.2.2.1
      rw [e1] at h7
      exact sub_unique (hasNorm_iff.1 h7) hNp0
    · have h8 := hψ.2.2.2.2.2.2.2.1
      rw [e2] at h8
      exact sub_unique (hasNorm_iff.1 h8) hNm0
  · intro B hB hN ψp ψm NB' NpB NmB hDB x hxB
    exact hkey B ⟨hB, hN⟩ ψp ψm NB' NpB NmB hDB x hxB

theorem part2 (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ) (hN : HasNorm A φ N) :
    (∃ a : Nat → A.Carrier, IsNormAttainingSeq A φ N a) ∧
      (∀ (a : Nat → A.Carrier) (B : A.Carrier → Prop),
        IsNormAttainingSeq A φ N a → (∀ n, B (a n)) → HasSubNorm A B φ N) := by
  have h2 := sub_iff.1 (hasNorm_iff.1 hN)
  constructor
  · have hex : ∀ n : ℕ, ∃ x, A.norm x ≤ 1 ∧
        (0 ≤ N - 1 / ((n : ℝ) + 1) → N - 1 / ((n : ℝ) + 1) < ‖cC (φ x)‖) := by
      intro n
      by_cases hc : 0 ≤ N - 1 / ((n : ℝ) + 1)
      · by_contra hne
        push Not at hne
        have := h2.2.2 _ hc (fun x _ hn => (hne x hn).2)
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · exact ⟨A.zero, by rw [A.norm_zero]; norm_num, fun h => absurd h hc⟩
    choose a ha1 ha2 using hex
    refine ⟨a, ha1, fun M hM hMN => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hMN)
    refine ⟨n, ?_⟩
    have hc : 0 ≤ N - 1 / ((n : ℝ) + 1) := by linarith
    have := ha2 n hc
    rw [absSq_eq]
    have hlt : M < ‖cC (φ (a n))‖ := by linarith
    exact mul_self_lt_mul_self hM hlt
  · intro a B ha hB
    rw [sub_iff]
    refine ⟨h2.1, fun x _ hn => h2.2.1 x trivial hn, fun M hM h => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := ha.2 M hM hlt
    have := h (a n) (hB n) (ha.1 n)
    rw [absSq_eq] at hn
    have := mul_self_le_mul_self (norm_nonneg _) this
    linarith

end

abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

def ofC (z : ℂ) : Cpx := ⟨z.re, z.im⟩

@[simp] lemma cC_ofC (z : ℂ) : cC (ofC z) = z := rfl

lemma cC_one : cC Cpx.one = 1 := by apply Complex.ext <;> simp [cC, Cpx.one]

lemma absSq_eq' (c : Cpx) : Cpx.absSq c = ‖cC c‖ ^ 2 := by rw [absSq_eq, sq]

noncomputable def M2A : CStarAlgebra where
  Carrier := M2
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul c x := cC c • x
  mul := (· * ·)
  star := star
  norm x := ‖x‖
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul x := by simp only [cC_one, one_smul]
  mul_smul a b x := by simp only [cC_mul, mul_smul]
  smul_add a x y := smul_add _ _ _
  add_smul a b x := by simp only [cC_add, add_smul]
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  smul_mul c x y := smul_mul_assoc _ _ _
  mul_smul_right c x y := mul_smul_comm _ _ _
  star_invol := star_star
  star_add := star_add
  star_smul c x := by rw [star_smul, cC_conj]; rfl
  star_mul := star_mul
  norm_nonneg x := norm_nonneg x
  norm_zero := norm_zero
  norm_eq_zero_iff x := norm_eq_zero
  norm_add_le := norm_add_le
  norm_smul c x := by rw [norm_smul, absSq_eq]; ring
  norm_submult := norm_mul_le
  norm_star := norm_star
  norm_cstar x := CStarRing.norm_star_mul_self (x := (x : M2))

noncomputable def E11 : M2 := Matrix.diagonal ![1, 0]
noncomputable def E22 : M2 := Matrix.diagonal ![0, 1]
noncomputable def DD : M2 := Matrix.diagonal ![1, -1]
noncomputable def E12 : M2 := !![0, 1; 0, 0]
noncomputable def E21 : M2 := !![0, 0; 1, 0]

lemma norm_diag_le (v : Fin 2 → ℂ) (h0 : ‖v 0‖ ≤ 1) (h1 : ‖v 1‖ ≤ 1) :
    ‖(Matrix.diagonal v : M2)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

lemma nE11 : ‖E11‖ ≤ 1 := norm_diag_le _ (by simp) (by simp)
lemma nE22 : ‖E22‖ ≤ 1 := norm_diag_le _ (by simp) (by simp)
lemma nDD : ‖DD‖ ≤ 1 := norm_diag_le _ (by simp) (by simp)
lemma nOne : ‖(1 : M2)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one]; exact norm_diag_le _ (by simp) (by simp)

lemma entry0 (x : M2) : ‖x 0 0‖ ≤ ‖x‖ := by
  have e : E11 * x * E11 = Matrix.diagonal ![x 0 0, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ‖x 0 0‖ ≤ ‖E11 * x * E11‖ := by
    rw [e, Matrix.l2_opNorm_diagonal]
    exact norm_le_pi_norm (![x 0 0, 0] : Fin 2 → ℂ) 0
  calc ‖x 0 0‖ ≤ ‖E11 * x * E11‖ := h1
    _ ≤ ‖E11‖ * ‖x‖ * ‖E11‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖x‖ * 1 := by gcongr <;> exact nE11
    _ = ‖x‖ := by ring

lemma entry1 (x : M2) : ‖x 1 1‖ ≤ ‖x‖ := by
  have e : E22 * x * E22 = Matrix.diagonal ![0, x 1 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E22, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ‖x 1 1‖ ≤ ‖E22 * x * E22‖ := by
    rw [e, Matrix.l2_opNorm_diagonal]
    exact norm_le_pi_norm (![0, x 1 1] : Fin 2 → ℂ) 1
  calc ‖x 1 1‖ ≤ ‖E22 * x * E22‖ := h1
    _ ≤ ‖E22‖ * ‖x‖ * ‖E22‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖x‖ * 1 := by gcongr <;> exact nE22
    _ = ‖x‖ := by ring

noncomputable def fφ (x : M2) : Cpx := ofC (x 0 0 - x 1 1)
noncomputable def fp (x : M2) : Cpx := ofC (x 0 0)
noncomputable def fm (x : M2) : Cpx := ofC (x 1 1)

lemma sub_of {B : M2 → Prop} {f : M2 → Cpx} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x : M2, ‖cC (f x)‖ ≤ K * ‖x‖) (x0 : M2) (hx0 : B x0) (hn0 : ‖x0‖ ≤ 1)
    (he : ‖cC (f x0)‖ = K) : HasSubNorm M2A B f K := by
  apply sub_iff.2
  refine ⟨hK, fun x _ hn => ?_, fun M _ h => ?_⟩
  · change M2 at x
    have hn' : ‖x‖ ≤ 1 := hn
    calc ‖cC (f x)‖ ≤ K * ‖x‖ := hb x
      _ ≤ K * 1 := by gcongr
      _ = K := by ring
  · rw [← he]; exact h x0 hx0 hn0

lemma bφ (x : M2) : ‖cC (fφ x)‖ ≤ 2 * ‖x‖ := by
  simp only [fφ, cC_ofC]
  calc ‖x 0 0 - x 1 1‖ ≤ ‖x 0 0‖ + ‖x 1 1‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add (entry0 x) (entry1 x)
    _ = 2 * ‖x‖ := by ring

lemma bp (x : M2) : ‖cC (fp x)‖ ≤ 1 * ‖x‖ := by simp only [fp, cC_ofC, one_mul]; exact entry0 x
lemma bm (x : M2) : ‖cC (fm x)‖ ≤ 1 * ‖x‖ := by simp only [fm, cC_ofC, one_mul]; exact entry1 x

lemma subφ {B : M2 → Prop} (h : B DD) : HasSubNorm M2A B fφ 2 :=
  sub_of (by norm_num) bφ DD h nDD (by simp [fφ, DD]; norm_num)
lemma subp {B : M2 → Prop} (h : B E11) : HasSubNorm M2A B fp 1 :=
  sub_of (by norm_num) bp E11 h nE11 (by simp [fp, E11])
lemma subm {B : M2 → Prop} (h : B E22) : HasSubNorm M2A B fm 1 :=
  sub_of (by norm_num) bm E22 h nE22 (by simp [fm, E22])

lemma lin_entry (i : Fin 2) : IsLinear M2A (fun x : M2 => ofC (x i i)) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩
  · apply cC_inj; rw [cC_add]; rfl
  · apply cC_inj; rw [cC_mul]; rfl

lemma pos_entry (i : Fin 2) : IsPositive M2A (fun x : M2 => ofC (x i i)) := by
  intro x
  change M2 at x
  show 0 ≤ ((star x * x) i i).re ∧ ((star x * x) i i).im = 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  constructor
  · nlinarith [sq_nonneg (x 0 i).re, sq_nonneg (x 0 i).im, sq_nonneg (x 1 i).re,
      sq_nonneg (x 1 i).im]
  · ring

lemma linφ : IsLinear M2A fφ := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩
  · change M2 at x y
    apply cC_inj; rw [cC_add]; simp only [fφ, cC_ofC]; show (x + y) 0 0 - (x + y) 1 1 = _
    simp; ring
  · change M2 at x
    apply cC_inj; rw [cC_mul]; simp only [fφ, cC_ofC]; show (cC c • x) 0 0 - (cC c • x) 1 1 = _
    simp; ring

lemma saφ : IsSelfAdjoint M2A fφ := by
  intro x
  change M2 at x
  apply cC_inj; rw [cC_conj]; simp only [fφ, cC_ofC]
  show (star x) 0 0 - (star x) 1 1 = _
  simp [Matrix.star_apply]

lemma decOn (B : M2 → Prop) (hD : B DD) (h1 : B E11) (h2 : B E22) :
    IsJordanDecompOn M2A B fφ fp fm 2 1 1 := by
  have lp := lin_entry 0
  have lm := lin_entry 1
  have pp := pos_entry 0
  have pm := pos_entry 1
  refine ⟨⟨fun x y _ _ => lp.1 x y, fun c x _ => lp.2 c x⟩,
    ⟨fun x y _ _ => lm.1 x y, fun c x _ => lm.2 c x⟩, fun x _ => pp x, fun x _ => pm x,
    fun x _ => ?_, subφ (B := B) hD, subp h1, subm h2, by norm_num⟩
  apply cC_inj
  simp only [cC_add, cC_neg, fφ, fp, fm, cC_ofC]
  ring

def Diag (x : M2) : Prop := x 0 1 = 0 ∧ x 1 0 = 0

lemma diag_sub : IsCStarSubalgebra M2A Diag := by
  refine ⟨⟨rfl, rfl⟩, fun x y hx hy => ?_, fun c x hx => ?_, fun x y hx hy => ?_, fun x hx => ?_⟩ <;>
    change M2 at x <;> try change M2 at y
  · show (x + y) 0 1 = 0 ∧ (x + y) 1 0 = 0
    simp [hx.1, hx.2, hy.1, hy.2]
  · show (cC c • x) 0 1 = 0 ∧ (cC c • x) 1 0 = 0
    simp [hx.1, hx.2]
  · show (x * y) 0 1 = 0 ∧ (x * y) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2]
  · show (star x) 0 1 = 0 ∧ (star x) 1 0 = 0
    simp [Matrix.star_apply, hx.1, hx.2]

lemma univ_sub : IsCStarSubalgebra M2A (fun _ => True) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ => trivial⟩

lemma dDD : Diag DD := by simp [Diag, DD]
lemma dE11 : Diag E11 := by simp [Diag, E11]
lemma dE22 : Diag E22 := by simp [Diag, E22]

/-- Values of any Jordan decomposition on the diagonal matrix units. -/
lemma diag_vals {B : M2 → Prop} (hsub : IsCStarSubalgebra M2A B) (h1 : B E11)
    (h2 : B E22) {q r : M2 → Cpx} {NB Nq Nr : ℝ}
    (hD : IsJordanDecompOn M2A B fφ q r NB Nq Nr) (hN : HasSubNorm M2A B fφ 2) :
    cC (q E11) = 1 ∧ cC (q E22) = 0 ∧ cC (r E11) = 0 ∧ cC (r E22) = 1 := by
  obtain ⟨hql, hrl, hqp, hrp, hdec, hNB, hNq, hNr, hsum⟩ := hD
  have eNB : NB = 2 := sub_unique hNB hN
  have s11 : M2A.mul (M2A.star E11) E11 = E11 := by
    show star E11 * E11 = E11
    ext a b; fin_cases a <;> fin_cases b <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two]
  have s22 : M2A.mul (M2A.star E22) E22 = E22 := by
    show star E22 * E22 = E22
    ext a b; fin_cases a <;> fin_cases b <;> simp [E22, Matrix.mul_apply, Fin.sum_univ_two]
  have pa := hqp E11 h1; rw [s11] at pa
  have pb := hqp E22 h2; rw [s22] at pb
  have pc := hrp E11 h1; rw [s11] at pc
  have pd := hrp E22 h2; rw [s22] at pd
  have d1 := congrArg cC (hdec E11 h1)
  have d2 := congrArg cC (hdec E22 h2)
  simp only [cC_add, cC_neg] at d1 d2
  have v1 : cC (fφ E11) = 1 := by simp [fφ, E11]
  have v2 : cC (fφ E22) = -1 := by simp [fφ, E22]
  rw [v1] at d1; rw [v2] at d2
  have eone : M2A.add E11 E22 = (1 : M2) := by
    show E11 + E22 = 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [E11, E22]
  have hone : B (M2A.add E11 E22) := hsub.2.1 _ _ h1 h2
  have qone := congrArg cC (hql.1 E11 E22 h1 h2)
  have rone := congrArg cC (hrl.1 E11 E22 h1 h2)
  rw [cC_add] at qone rone
  have nq := (sub_iff.1 hNq).2.1 _ hone (by rw [eone]; exact nOne)
  have nr := (sub_iff.1 hNr).2.1 _ hone (by rw [eone]; exact nOne)
  rw [qone] at nq; rw [rone] at nr
  have rq := (Complex.re_le_norm (cC (q E11) + cC (q E22))).trans nq
  have rr := (Complex.re_le_norm (cC (r E11) + cC (r E22))).trans nr
  simp only [Complex.add_re] at rq rr
  have d1r := congrArg Complex.re d1
  have d2r := congrArg Complex.re d2
  have d1i := congrArg Complex.im d1
  have d2i := congrArg Complex.im d2
  simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.add_im, Complex.neg_im,
    Complex.one_im] at d1r d2r d1i d2i
  have ra : (cC (q E11)).re = (q E11).re := rfl
  have ia : (cC (q E11)).im = (q E11).im := rfl
  have rb : (cC (q E22)).re = (q E22).re := rfl
  have ib : (cC (q E22)).im = (q E22).im := rfl
  have rc : (cC (r E11)).re = (r E11).re := rfl
  have ic : (cC (r E11)).im = (r E11).im := rfl
  have rd : (cC (r E22)).re = (r E22).re := rfl
  have id : (cC (r E22)).im = (r E22).im := rfl
  rw [ra, rb] at rq; rw [rc, rd] at rr
  rw [ra, rc] at d1r; rw [rb, rd] at d2r
  have hb0 : (q E22).re = 0 := by linarith [pa.1, pb.1, pc.1, pd.1]
  have hc0 : (r E11).re = 0 := by linarith [pa.1, pb.1, pc.1, pd.1]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · rw [ra]; simp; linarith
  · rw [ia]; simp; exact pa.2
  · rw [rb]; simp; exact hb0
  · rw [ib]; simp; exact pb.2
  · rw [rc]; simp; exact hc0
  · rw [ic]; simp; exact pc.2
  · rw [rd]; simp; linarith
  · rw [id]; simp; exact pd.2

lemma zero_of_forall {a : ℝ} (h : ∀ s : ℝ, 0 ≤ 1 + s * a) : a = 0 := by
  by_contra ha
  have := h (-2 / a)
  rw [div_mul_cancel₀ _ ha] at this
  linarith

lemma core {z w : ℂ}
    (h : ∀ c : ℂ, 0 ≤ (1 + c * z + (starRingEnd ℂ) c * w).re ∧
      (1 + c * z + (starRingEnd ℂ) c * w).im = 0) : z = 0 ∧ w = 0 := by
  have h1 : ∀ s : ℝ, 0 ≤ 1 + s * (z.re + w.re) := by
    intro s; have := (h (s : ℂ)).1; simp at this; linarith
  have h2 : ∀ s : ℝ, 0 ≤ 1 + s * (w.im - z.im) := by
    intro s; have := (h ((s : ℂ) * Complex.I)).1; simp at this; linarith
  have h3 := (h 1).2
  have h4 := (h Complex.I).2
  simp at h3 h4
  have a1 := zero_of_forall h1
  have a2 := zero_of_forall h2
  constructor <;> apply Complex.ext <;> simp <;> linarith

lemma linU {q : M2 → Cpx} (hl : IsLinearOn M2A (fun _ => True) q) :
    (∀ a b : M2, cC (q (a + b)) = cC (q a) + cC (q b)) ∧
    (∀ (c : ℂ) (a : M2), cC (q (c • a)) = c * cC (q a)) := by
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · have := congrArg cC (hl.1 a b trivial trivial)
    rw [cC_add] at this; exact this
  · have := congrArg cC (hl.2 (ofC c) a trivial)
    rw [cC_mul] at this; exact this

lemma offd_p {q : M2 → Cpx} (hl : IsLinearOn M2A (fun _ => True) q)
    (hp : IsPositiveOn M2A (fun _ => True) q) (h11 : cC (q E11) = 1) (h22 : cC (q E22) = 0) :
    cC (q E12) = 0 ∧ cC (q E21) = 0 := by
  obtain ⟨hadd, hsm⟩ := linU hl
  apply core
  intro c
  have hpos := hp (E11 + c • E12) trivial
  have e : M2A.mul (M2A.star (E11 + c • E12)) (E11 + c • E12) =
      E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22 := by
    show star (E11 + c • E12) * (E11 + c • E12) = _
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [E11, E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]
  rw [e] at hpos
  have hv : cC (q (E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22)) =
      1 + c * cC (q E12) + (starRingEnd ℂ) c * cC (q E21) := by
    rw [hadd, hadd, hadd, hsm, hsm, hsm, h11, h22]; ring
  have r1 : (q (E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22)).re =
      (cC (q (E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22))).re := rfl
  have r2 : (q (E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22)).im =
      (cC (q (E11 + c • E12 + (starRingEnd ℂ c) • E21 + ((Complex.normSq c : ℂ)) • E22))).im := rfl
  rw [r1, r2, hv] at hpos
  exact hpos

lemma offd_m {q : M2 → Cpx} (hl : IsLinearOn M2A (fun _ => True) q)
    (hp : IsPositiveOn M2A (fun _ => True) q) (h11 : cC (q E11) = 0) (h22 : cC (q E22) = 1) :
    cC (q E12) = 0 ∧ cC (q E21) = 0 := by
  obtain ⟨hadd, hsm⟩ := linU hl
  suffices H : cC (q E21) = 0 ∧ cC (q E12) = 0 from ⟨H.2, H.1⟩
  apply core
  intro c
  have hpos := hp (E22 + c • E21) trivial
  have e : M2A.mul (M2A.star (E22 + c • E21)) (E22 + c • E21) =
      E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11 := by
    show star (E22 + c • E21) * (E22 + c • E21) = _
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [E11, E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]
  rw [e] at hpos
  have hv : cC (q (E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11)) =
      1 + c * cC (q E21) + (starRingEnd ℂ) c * cC (q E12) := by
    rw [hadd, hadd, hadd, hsm, hsm, hsm, h11, h22]; ring
  have r1 : (q (E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11)).re =
      (cC (q (E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11))).re := rfl
  have r2 : (q (E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11)).im =
      (cC (q (E22 + c • E21 + (starRingEnd ℂ c) • E12 + ((Complex.normSq c : ℂ)) • E11))).im := rfl
  rw [r1, r2, hv] at hpos
  exact hpos

lemma uniq_univ {q r : M2 → Cpx} {NB Nq Nr : ℝ}
    (hD : IsJordanDecompOn M2A (fun _ => True) fφ q r NB Nq Nr) :
    ∀ x : M2, q x = fp x ∧ r x = fm x := by
  obtain ⟨a11, a22, b11, b22⟩ := diag_vals univ_sub trivial trivial hD (subφ trivial)
  obtain ⟨a12, a21⟩ := offd_p hD.1 hD.2.2.1 a11 a22
  obtain ⟨b12, b21⟩ := offd_m hD.2.1 hD.2.2.2.1 b11 b22
  obtain ⟨qa, qs⟩ := linU hD.1
  obtain ⟨ra, rs⟩ := linU hD.2.1
  intro x
  have ex : x = x 0 0 • E11 + x 1 1 • E22 + x 0 1 • E12 + x 1 0 • E21 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E11, E12, E21, E22]
  constructor <;> apply cC_inj <;> rw [ex]
  · rw [qa, qa, qa, qs, qs, qs, qs, a11, a22, a12, a21]
    simp [fp, E11, E12, E21, E22]
  · rw [ra, ra, ra, rs, rs, rs, rs, b11, b22, b12, b21]
    simp [fm, E11, E12, E21, E22]

lemma uniq_diag {q r : M2 → Cpx} {NB Nq Nr : ℝ}
    (hD : IsJordanDecompOn M2A Diag fφ q r NB Nq Nr) :
    ∀ x : M2, Diag x → q x = fp x ∧ r x = fm x := by
  obtain ⟨a11, a22, b11, b22⟩ := diag_vals diag_sub dE11 dE22 hD (subφ dDD)
  intro x hx
  have ex : x = M2A.add (M2A.smul (ofC (x 0 0)) E11) (M2A.smul (ofC (x 1 1)) E22) := by
    show x = (x 0 0) • E11 + (x 1 1) • E22
    ext a b; fin_cases a <;> fin_cases b <;> simp [E11, E22, hx.1, hx.2]
  have hs1 : Diag (M2A.smul (ofC (x 0 0)) E11) := diag_sub.2.2.1 _ _ dE11
  have hs2 : Diag (M2A.smul (ofC (x 1 1)) E22) := diag_sub.2.2.1 _ _ dE22
  constructor <;> apply cC_inj <;> rw [ex]
  · rw [hD.1.1 _ _ hs1 hs2, hD.1.2 _ _ dE11, hD.1.2 _ _ dE22, cC_add, cC_mul, cC_mul, a11, a22]
    show _ = (M2A.add (M2A.smul (ofC (x 0 0)) E11) (M2A.smul (ofC (x 1 1)) E22) : M2) 0 0
    show _ = ((x 0 0) • E11 + (x 1 1) • E22 : M2) 0 0
    simp [E11, E22]
  · rw [hD.2.1.1 _ _ hs1 hs2, hD.2.1.2 _ _ dE11, hD.2.1.2 _ _ dE22, cC_add, cC_mul, cC_mul,
      b11, b22]
    show _ = ((x 0 0) • E11 + (x 1 1) • E22 : M2) 1 1
    simp [E11, E22]

def Fam (B : M2 → Prop) : Prop := B = Diag ∨ B = fun _ => True

noncomputable def S3 : SeparableJordanSystem where
  A := M2A
  φ := fφ
  N := 2
  φ_linear := linφ
  φ_selfAdj := saφ
  φ_norm := hasNorm_iff.2 (subφ trivial)
  InFamily := Fam
  family_subalg B hB := by
    rcases hB with rfl | rfl
    · exact diag_sub
    · exact univ_sub
  family_directed B1 B2 _ _ :=
    ⟨fun _ => True, Or.inr rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  family_cover_norm x := ⟨fun _ => True, Or.inr rfl, trivial, subφ trivial⟩
  sep_exists B hB := by
    rcases hB with rfl | rfl
    · exact ⟨fp, fm, 2, 1, 1, decOn Diag dDD dE11 dE22⟩
    · exact ⟨fp, fm, 2, 1, 1, decOn _ trivial trivial trivial⟩
  sep_unique B hB p1 m1 p2 m2 NB a b c d h1 h2 x hx := by
    rcases hB with rfl | rfl
    · obtain ⟨u1, v1⟩ := uniq_diag h1 x hx
      obtain ⟨u2, v2⟩ := uniq_diag h2 x hx
      exact ⟨u1.trans u2.symm, v1.trans v2.symm⟩
    · obtain ⟨u1, v1⟩ := uniq_univ h1 x
      obtain ⟨u2, v2⟩ := uniq_univ h2 x
      exact ⟨u1.trans u2.symm, v1.trans v2.symm⟩

theorem part3 : ∃ S : SeparableJordanSystem,
      (∃ x y : S.A.Carrier, S.A.mul x y ≠ S.A.mul y x) ∧
      0 < S.N ∧
      (∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∃ x, φp x ≠ Cpx.zero) ∧ (∃ y, φm y ≠ Cpx.zero)) ∧
      (∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z) := by
  refine ⟨S3, ⟨E12, E21, ?_⟩, ?_, ⟨fp, fm, 1, 1,
    glob_of_on (decOn (fun _ => True) trivial trivial trivial), ⟨E11, ?_⟩, ⟨E22, ?_⟩⟩,
    ⟨Diag, Or.inl rfl, subφ dDD, E12, ?_⟩⟩
  · show E12 * E21 ≠ E21 * E12
    intro h
    have := congrFun (congrFun h 0) 0
    simp [E12, E21, Matrix.mul_apply] at this
  · show (0 : ℝ) < 2
    norm_num
  · intro h
    have := congrArg Cpx.re h
    simp [fp, E11, ofC, Cpx.zero] at this
  · intro h
    have := congrArg Cpx.re h
    simp [fm, E22, ofC, Cpx.zero] at this
  · simp [Diag, E12]

end OMA.S_mo_208976.Pf

theorem OMA.solution : type_of% @OMA.S_mo_208976.main :=
  ⟨fun S => OMA.S_mo_208976.Pf.part1 S,
    fun A φ N h => OMA.S_mo_208976.Pf.part2 A φ N h, OMA.S_mo_208976.Pf.part3⟩
