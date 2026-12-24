import OMAStatements.S_mo_461591
import Mathlib

open OMA.S_mo_461591

private lemma hasNo_int : HasNoNonzeroInfDiv ℤ := by
  intro x hx
  by_contra hne
  have hpos : 1 ≤ x.natAbs + 1 := by omega
  obtain ⟨y, hy⟩ := hx (x.natAbs + 1) hpos
  rw [nsmul_eq_mul] at hy
  have hdvd : (x.natAbs + 1 : ℕ) ∣ x.natAbs := by
    refine ⟨y.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hy
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1.symm
  have hle : x.natAbs + 1 ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
  omega

private lemma hasNo_zmod (d : ℕ) (hd : 1 ≤ d) : HasNoNonzeroInfDiv (ZMod d) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx d hd
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hy
  exact hy.symm

private lemma hasNo_of_fg (G : Type) [AddCommGroup G] (hfg : AddGroup.FG G) :
    HasNoNonzeroInfDiv G := by
  have := hfg
  obtain ⟨r, ι, hfin, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have := hfin
  intro x hx
  apply φ.injective
  rw [map_zero]
  have hφx : IsInfDivisible (φ x) := fun n hn => by
    obtain ⟨y, hy⟩ := hx n hn
    exact ⟨φ y, by rw [← map_nsmul, hy]⟩
  apply Prod.ext
  · ext i
    apply hasNo_int ((φ x).1 i)
    intro n hn
    obtain ⟨y, hy⟩ := hφx n hn
    exact ⟨y.1 i, by have h := congrArg (fun q => q.1 i) hy; simpa using h⟩
  · apply DirectSum.ext; intro j
    have hd : 1 ≤ p j ^ e j := Nat.one_le_pow _ _ (hp j).pos
    apply hasNo_zmod (p j ^ e j) hd ((φ x).2 j)
    intro n hn
    obtain ⟨y, hy⟩ := hφx n hn
    exact ⟨y.2 j, by have h := DFunLike.congr_fun (congrArg Prod.snd hy) j; change (n • y.2) j = (φ x).2 j at h; rwa [DirectSum.smul_apply] at h⟩

private lemma fg_of_surj {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hsurj : Function.Surjective f) (hfg : AddGroup.FG G) : AddGroup.FG H := by
  have := hfg
  rw [AddGroup.fg_iff] at hfg ⊢
  obtain ⟨S, hS, hSfin⟩ := hfg
  refine ⟨f '' S, ?_, hSfin.image f⟩
  have htop : AddSubgroup.map f (AddSubgroup.closure S) = ⊤ := by
    rw [hS]; exact AddSubgroup.map_top_of_surjective f hsurj
  rwa [AddMonoidHom.map_closure] at htop

private lemma fg_of_ext {G Q : Type} [AddCommGroup G] [AddCommGroup Q]
    (f : G →+ Q) (hsurj : Function.Surjective f)
    (hker : AddGroup.FG f.ker) (hQ : AddGroup.FG Q) : AddGroup.FG G := by
  rw [AddGroup.fg_iff] at hker hQ ⊢
  obtain ⟨Sk, hSk, hSkfin⟩ := hker
  obtain ⟨Sq, hSq, hSqfin⟩ := hQ
  have hlift : ∀ q ∈ Sq, ∃ g : G, f g = q := fun q _ => hsurj q
  choose lift hlift_eq using hlift
  let Sq' : Set G := {g | ∃ q : Sq, g = lift q.1 q.2}
  have hSq'fin : Sq'.Finite := by
    have := hSqfin.to_subtype
    exact Set.finite_range (fun q : Sq => lift q.1 q.2) |>.subset (by rintro g ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  refine ⟨Subtype.val '' Sk ∪ Sq', ?_, (hSkfin.image Subtype.val).union hSq'fin⟩
  rw [eq_top_iff]
  intro g _
  have hfg_mem : f g ∈ AddSubgroup.closure Sq := by rw [hSq]; trivial
  have hpull_all : ∀ q : Q, q ∈ AddSubgroup.closure Sq → ∃ g' ∈ AddSubgroup.closure Sq', f g' = q := by
    intro q hq_mem
    induction hq_mem using AddSubgroup.closure_induction with
    | mem q hq =>
      refine ⟨lift q hq, AddSubgroup.subset_closure ⟨⟨q, hq⟩, rfl⟩, hlift_eq q hq⟩
    | zero => exact ⟨0, zero_mem _, map_zero f⟩
    | add a b _ _ iha ihb =>
      obtain ⟨ga, hga, hfa⟩ := iha
      obtain ⟨gb, hgb, hfb⟩ := ihb
      exact ⟨ga + gb, add_mem hga hgb, by rw [map_add, hfa, hfb]⟩
    | neg a _ iha =>
      obtain ⟨ga, hga, hfa⟩ := iha
      exact ⟨-ga, neg_mem hga, by rw [map_neg, hfa]⟩
  obtain ⟨g', hg', hfeq⟩ := hpull_all (f g) hfg_mem
  have hdiff_ker : g - g' ∈ f.ker := by
    change f (g - g') = 0; rw [map_sub, hfeq, sub_self]
  have hdiff_mem : g - g' ∈ AddSubgroup.closure (Subtype.val '' Sk) := by
    have hmem : (⟨g - g', hdiff_ker⟩ : f.ker) ∈ AddSubgroup.closure Sk := by rw [hSk]; trivial
    change g - g' ∈ AddSubgroup.closure ((f.ker.subtype : f.ker →+ G) '' Sk)
    rw [← AddMonoidHom.map_closure]
    exact ⟨⟨g - g', hdiff_ker⟩, hmem, rfl⟩
  have h1 : g - g' ∈ AddSubgroup.closure (Subtype.val '' Sk ∪ Sq') :=
    AddSubgroup.closure_mono Set.subset_union_left hdiff_mem
  have h2 : g' ∈ AddSubgroup.closure (Subtype.val '' Sk ∪ Sq') :=
    AddSubgroup.closure_mono Set.subset_union_right hg'
  simpa using add_mem h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_461591.main := by
  refine ⟨fun G _ hfg => ⟨hasNo_of_fg G hfg, fun x hx _ => hasNo_of_fg G hfg x hx⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hasNo_int, hasNo_zmod, ?_⟩⟩
  · intro G H _ _ f hinj hH x hx
    apply hinj; rw [map_zero]
    exact hH (f x) fun n hn => by obtain ⟨y, hy⟩ := hx n hn; exact ⟨f y, by rw [← map_nsmul, hy]⟩
  · intro G H _ _ f hsurj hfg
    have hH := fg_of_surj f hsurj hfg
    exact ⟨hH, hasNo_of_fg H hH⟩
  · intro G Q _ _ f hsurj hker hQ
    have hG := fg_of_ext f hsurj hker hQ
    exact ⟨hG, hasNo_of_fg G hG⟩
  · intro G H _ _ f x hx n hn
    obtain ⟨y, hy⟩ := hx n hn
    exact ⟨f y, by rw [← map_nsmul, hy]⟩
  · intro k _ _
    have hdiv : ∀ x : k, IsInfDivisible x := fun x n hn => by
      have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact ⟨x / n, by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn0]⟩
    exact ⟨hdiv, fun hno => one_ne_zero (hno 1 (hdiv 1))⟩
  · have hdiv_c : ∀ z : ℂˣ, IsInfDivisibleMul z := fun z n hn => by
      let w : ℂ := Complex.exp (Complex.log (z : ℂ) / n)
      have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
      refine ⟨Units.mk0 w hw_ne, Units.ext ?_⟩
      change w ^ n = (z : ℂ)
      rw [show w = Complex.exp (Complex.log (z : ℂ) / n) from rfl, ← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hn0, Complex.exp_log z.ne_zero]
    have hne : (-1 : ℂˣ) ≠ 1 := fun h => by
      have := congrArg Units.val h; norm_num at this
    have hsq : (-1 : ℂˣ) ^ 2 = 1 := Units.ext (by norm_num)
    exact ⟨hdiv_c, hne, hsq, hdiv_c (-1)⟩
  · let mk := QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℚ))
    let x : QModZ := mk (1 / 2)
    have hne : x ≠ 0 := by
      intro h0
      rw [show x = mk (1 / 2) from rfl, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨m, hm⟩ := h0
      rw [zsmul_eq_mul, mul_one] at hm
      have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * m = 1)
      omega
    have h2 : 2 • x = 0 := by
      change mk (2 • (1 / 2 : ℚ)) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by norm_num⟩
    have hdiv : IsInfDivisible x := fun n hn => by
      refine ⟨mk (1 / (2 * (n : ℚ))), ?_⟩
      change mk (n • (1 / (2 * (n : ℚ)))) = mk (1 / 2)
      congr 1
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [nsmul_eq_mul]; field_simp
    exact ⟨x, hne, h2, hdiv, fun hno => hne (hno x hdiv ⟨2, by decide, h2⟩)⟩
  · intro k _ p hp hchar hdiv
    obtain ⟨y, hy⟩ := hdiv p hp.pos
    rw [nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul] at hy
    exact zero_ne_one hy
