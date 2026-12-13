import OMAStatements.S_mo_130836

open CategoryTheory CategoryTheory.Abelian Cardinal
open scoped Cardinal

namespace OMA.Mo130836

abbrev P := ℕ → ℤ
abbrev Circle := AddCircle (1 : ℚ)
abbrev I := Set (Set ℕ)
abbrev T := DirectSum I (fun _ => Circle)
abbrev R := DirectSum I (fun _ => ℚ)
abbrev piQ : ℚ →+ Circle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
abbrev iQ : ℤ →+ ℚ := Int.castAddHom ℚ
abbrev K (A : Type) [AddCommGroup A] (p : ℕ) := AddSubgroup.torsionBy A (p : ℤ)

lemma piQ_zero (q : ℚ) : piQ q = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  change ((q : Circle) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  simp [AddSubgroup.mem_zmultiples_iff]

lemma f_exact (S : ShortComplex AddCommGrpCat.{0}) : S.Exact ↔ Function.Exact S.f.hom S.g.hom :=
  ShortComplex.ab_exact_iff_function_exact S

noncomputable abbrev ses : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom iQ) (AddCommGrpCat.ofHom piQ) (by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact (piQ_zero (z : ℚ)).2 ⟨z, rfl⟩)

lemma ses_exact : ses.ShortExact := by
  have m : Mono ses.f := (AddCommGrpCat.mono_iff_injective _).mpr (show Function.Injective (Int.cast : ℤ → ℚ) from Int.cast_injective)
  have e : Epi ses.g := (AddCommGrpCat.epi_iff_surjective _).mpr QuotientAddGroup.mk_surjective
  exact ShortComplex.ShortExact.mk' ((f_exact ses).mpr (fun q => piQ_zero q)) m e

lemma extend {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [DivisibleBy D ℤ]
    (i : A →+ B) (hi : Function.Injective i) (f : A →+ D) : ∃ g : B →+ D, g.comp i = f := by
  have : Mono (AddCommGrpCat.ofHom i) := (AddCommGrpCat.mono_iff_injective _).mpr hi
  obtain ⟨g, hg⟩ := Injective.factors (AddCommGrpCat.ofHom f) (AddCommGrpCat.ofHom i)
  exact ⟨g.hom, congrArg AddCommGrpCat.Hom.hom hg⟩

noncomputable instance circleDiv : DivisibleBy Circle ℤ :=
  QuotientAddGroup.mk_surjective.divisibleBy piQ (fun a n => map_zsmul piQ n a)

lemma homDiv {A D : Type} [AddCommGroup A] [AddCommGroup D] [DivisibleBy D ℤ]
    (hA : ∀ n : ℤ, n ≠ 0 → Function.Injective (fun a : A => n • a)) :
    ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun f : A →+ D => n • f) := by
  intro n hn f
  let i : A →+ A := ⟨⟨(n • ·), smul_zero n⟩, smul_add n⟩
  obtain ⟨g, hg⟩ := extend i (hA n hn) f
  refine ⟨g, AddMonoidHom.ext fun x => ?_⟩
  have hh : g (i x) = f x := DFunLike.congr_fun hg x
  change n • g x = f x
  rwa [← map_zsmul]

section
variable [HasExt.{0} AddCommGrpCat.{0}]

abbrev E (A : Type) [AddCommGroup A] := Ext (AddCommGrpCat.of A) (AddCommGrpCat.of ℤ) 1

noncomputable def delta (A : Type) [AddCommGroup A] : (A →+ Circle) →+ E A := by
  let φ : (A →+ Circle) →+ ((AddCommGrpCat.of A) ⟶ (AddCommGrpCat.of Circle)) :=
    ⟨⟨AddCommGrpCat.ofHom, rfl⟩, fun _ _ => rfl⟩
  exact ((ses_exact.extClass).postcomp (AddCommGrpCat.of A) (rfl : 0 + 1 = 1)).comp
    (Ext.addEquiv₀.symm.toAddMonoidHom.comp φ)

lemma delta_surj (A : Type) [AddCommGroup A] : Function.Surjective (delta A) := by
  intro e
  have h := (f_exact _).mp (Ext.covariant_sequence_exact₁' (AddCommGrpCat.of A) ses_exact 0 1 rfl)
  obtain ⟨x, hx⟩ := (h e).mp (Ext.eq_zero_of_injective _)
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  exact ⟨f.hom, hx⟩

lemma delta_zero (A : Type) [AddCommGroup A] (f : A →+ Circle) :
    delta A f = 0 ↔ ∃ g : A →+ ℚ, piQ.comp g = f := by
  have h := (f_exact _).mp (Ext.covariant_sequence_exact₃' (AddCommGrpCat.of A) ses_exact 0 1 rfl)
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := (h (Ext.mk₀ (AddCommGrpCat.ofHom f))).mp hf
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    change (Ext.mk₀ g).comp (Ext.mk₀ ses.g) (rfl : 0 + 0 = 0) = _ at hx
    rw [Ext.mk₀_comp_mk₀] at hx
    exact ⟨g.hom, congrArg AddCommGrpCat.Hom.hom (Ext.addEquiv₀.symm.injective hx)⟩
  · rintro ⟨g, rfl⟩
    apply (h (Ext.mk₀ (AddCommGrpCat.ofHom (piQ.comp g)))).mpr
    refine ⟨Ext.mk₀ (AddCommGrpCat.ofHom g), ?_⟩
    change (Ext.mk₀ (AddCommGrpCat.ofHom g)).comp (Ext.mk₀ ses.g) (rfl : 0 + 0 = 0) = _
    exact Ext.mk₀_comp_mk₀ _ _

noncomputable abbrev extDiv : DivisibleBy (E P) ℤ := by
  letI : DivisibleBy (P →+ Circle) ℤ := divisibleByOfSMulRightSurj _ _ (fun {_} hn =>
    homDiv (fun n hn x y h => funext fun j => mul_left_cancel₀ hn (congrFun h j)) _ hn)
  exact (delta_surj P).divisibleBy (delta P) (fun a n => map_zsmul (delta P) n a)

noncomputable def ePull {A B : Type} [AddCommGroup A] [AddCommGroup B] (i : A →+ B) : E B →+ E A :=
  (Ext.mk₀ (AddCommGrpCat.ofHom i)).precomp (AddCommGrpCat.of ℤ) (rfl : 0 + 1 = 1)

lemma ePull_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (x : E C) : ePull f (ePull g x) = ePull (g.comp f) x := by
  change (Ext.mk₀ (AddCommGrpCat.ofHom f)).comp ((Ext.mk₀ (AddCommGrpCat.ofHom g)).comp x (rfl : 0 + 1 = 1)) (rfl : 0 + 1 = 1) = _
  rw [← Ext.comp_assoc _ _ _ (rfl : 0 + 0 = 0) (rfl : 0 + 1 = 1) (rfl : 0 + 0 + 1 = 1), Ext.mk₀_comp_mk₀]
  rfl

lemma ePull_id {A : Type} [AddCommGroup A] (x : E A) : ePull (AddMonoidHom.id A) x = x := by
  change (Ext.mk₀ (𝟙 (AddCommGrpCat.of A))).comp x (rfl : 0 + 1 = 1) = x
  simp

lemma delta_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (i : A →+ B) (f : B →+ Circle) :
    ePull i (delta B f) = delta A (f.comp i) := by
  change (Ext.mk₀ (AddCommGrpCat.ofHom i)).comp ((Ext.mk₀ (AddCommGrpCat.ofHom f)).comp ses_exact.extClass (rfl : 0 + 1 = 1)) (rfl : 0 + 1 = 1) = _
  rw [← Ext.comp_assoc _ _ _ (rfl : 0 + 0 = 0) (rfl : 0 + 1 = 1) (rfl : 0 + 0 + 1 = 1), Ext.mk₀_comp_mk₀]
  rfl

lemma pullProduct (ι A : Type) [AddCommGroup A] : ∃ f : E (ι → A) →+ (ι → E A), Function.Surjective f := by
  classical
  let iota : DirectSum ι (fun _ => A) →+ (ι → A) := ⟨⟨fun v k => v k, rfl⟩, fun _ _ => rfl⟩
  have hi : Function.Injective iota := fun x y h => DFinsupp.ext (fun k => congrFun h k)
  let j (i : ι) : A →+ (ι → A) := iota.comp (DirectSum.of (fun _ : ι => A) i)
  let φ : E (ι → A) →+ (ι → E A) := AddMonoidHom.pi fun i => ePull (j i)
  refine ⟨φ, ?_⟩
  intro v
  choose g hg using fun i => delta_surj A (v i)
  obtain ⟨h, hh⟩ := extend iota hi (DirectSum.toAddMonoid g)
  refine ⟨delta _ h, funext fun i => ?_⟩
  change ePull (j i) (delta _ h) = v i
  rw [delta_comp, ← hg i]
  congr 1
  apply AddMonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hh (DirectSum.of _ i x)
  change h (iota (DirectSum.of _ i x)) = DirectSum.toAddMonoid g (DirectSum.of _ i x) at hx
  rw [DirectSum.toAddMonoid_of] at hx
  exact hx

lemma extProduct : ∃ f : E P →+ (Nat.Primes → E P), Function.Surjective f := by
  have h := pullProduct Nat.Primes P
  have H : Nonempty (Nat.Primes ≃ ℕ) := nonempty_equiv_of_countable
  let e : ℕ ≃ Nat.Primes × ℕ := Nat.pairEquiv.symm.trans (Equiv.prodCongr H.some.symm (Equiv.refl ℕ))
  let f : (Nat.Primes → P) →+ P := ⟨⟨fun x n => x (e n).1 (e n).2, rfl⟩, fun _ _ => rfl⟩
  let g : P →+ (Nat.Primes → P) := ⟨⟨fun x p n => x (e.symm (p,n)), rfl⟩, fun _ _ => rfl⟩
  have hg : g.comp f = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro x
    funext p n
    change x (e (e.symm (p,n))).1 (e (e.symm (p,n))).2 = x p n
    rw [e.apply_symm_apply]
  have hf : Function.Surjective (ePull f) := by
    intro x
    exact ⟨ePull g x, by rw [ePull_comp, hg, ePull_id]⟩
  exact ⟨h.choose.comp (ePull f), h.choose_spec.comp hf⟩

end

abbrev Sm : HasExt.{0} AddCommGrpCat.{0} := hasExt_of_enoughInjectives _
abbrev E0 := letI := Sm; Ext (AddCommGrpCat.of P) (AddCommGrpCat.of ℤ) 1
abbrev E1 := letI := HasExt.standard AddCommGrpCat.{0}; Ext (AddCommGrpCat.of P) (AddCommGrpCat.of ℤ) 1

noncomputable def shrinkE : E1 ≃+ E0 := by
  letI : HasExt.{0} AddCommGrpCat.{0} := Sm
  letI := HasExt.standard AddCommGrpCat.{0}
  letI := HasDerivedCategory.standard AddCommGrpCat.{0}
  let e1 : E1 ≃+ _ := Ext.homAddEquiv
  let e0 : E0 ≃+ _ := Ext.homAddEquiv
  exact e1.trans e0.symm

lemma vanishes {f : P →+ ℤ} (hf : ∀ i : ℕ, f (Pi.single i 1) = 0) (x : P) (N : ℕ)
    (hx : ∀ i, N ≤ i → x i = 0) : f x = 0 := by
  classical
  have he : x = ∑ i ∈ Finset.range N, x i • (Pi.single i 1 : P) := by
    funext j
    simp only [Finset.sum_apply, zsmul_eq_mul]
    by_cases h : j < N
    · rw [Finset.sum_eq_single j] <;> simp_all [Finset.mem_range, eq_comm]
    · rw [hx j (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have : i ≠ j := by simp at hi; omega
      simp [Ne.symm this]
  calc
    f x = f (∑ i ∈ Finset.range N, x i • (Pi.single i 1 : P)) := congrArg f he
    _ = 0 := by simp only [map_sum, map_zsmul, hf, smul_zero, Finset.sum_const_zero]

lemma powWeight {f : P →+ ℤ} (hf : ∀ i : ℕ, f (Pi.single i 1) = 0)
    (p : ℕ) (hp : 1 < p) (x : P) : f (fun i => (p : ℤ)^i * x i) = 0 := by
  let y : P := fun i => (p : ℤ)^i * x i
  have hd (n : ℕ) : (p : ℤ)^n ∣ f y := by
    let z : P := fun i => if n ≤ i then (p : ℤ)^(i-n) * x i else 0
    have hz : f (y - ((p : ℤ)^n) • z) = 0 := by
      apply vanishes hf _ n
      intro i hi
      change (p : ℤ)^i * x i - (p : ℤ)^n * z i = 0
      simp only [z, if_pos hi]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi, sub_self]
    refine ⟨f z, ?_⟩
    rwa [map_sub, map_zsmul, sub_eq_zero] at hz
  change f y = 0
  by_contra hz
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr (hd (f y).natAbs))
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hle
  have hh : (f y).natAbs < p ^ (f y).natAbs := Nat.lt_pow_self hp
  omega

lemma specker_small : Function.Injective (fun f : P →+ ℤ => fun i : ℕ => f (Pi.single i 1)) := by
  intro f g hfg
  have hz : ∀ i : ℕ, (f - g) (Pi.single i 1) = 0 := by
    intro i
    exact sub_eq_zero.mpr (congrFun hfg i)
  apply AddMonoidHom.ext
  intro x
  let a : ℕ → ℤ := fun i => Nat.gcdA (2^i) (3^i)
  let b : ℕ → ℤ := fun i => Nat.gcdB (2^i) (3^i)
  have hh (i : ℕ) : (2 : ℤ)^i * a i + (3 : ℤ)^i * b i = 1 := by
    have hcop : Nat.Coprime (2^i) (3^i) := (show Nat.Coprime 2 3 by decide).pow _ _
    simpa [a, b, hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (2^i) (3^i)).symm
  have hx : x = (fun i => (2 : ℤ)^i * (a i * x i)) + (fun i => (3 : ℤ)^i * (b i * x i)) := by
    funext i
    change x i = (2 : ℤ)^i * (a i * x i) + (3 : ℤ)^i * (b i * x i)
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hh, one_mul]
  have h2 : (f - g) (fun i => (2 : ℤ)^i * (a i * x i)) = 0 := powWeight hz 2 (by decide) _
  have h3 : (f - g) (fun i => (3 : ℤ)^i * (b i * x i)) = 0 := powWeight hz 3 (by decide) _
  have hh' : (f - g) x = 0 := by rw [hx, map_add, h2, h3, add_zero]
  exact sub_eq_zero.mp hh'

lemma mkI : #I = 2 ^ 𝔠 := by rw [mk_set, mk_set_nat]
lemma ltI : 𝔠 < #I := by rw [mkI]; exact Cardinal.cantor _
lemma mkP : #P = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_nat, mk_int, aleph0_power_aleph0]
lemma mkCircle : #Circle ≤ ℵ₀ := by
  simpa using mk_le_of_surjective (QuotientAddGroup.mk_surjective : Function.Surjective piQ)

lemma upperBound : #(P →+ Circle) ≤ #I := by
  calc
    #(P →+ Circle) ≤ #(P → Circle) := mk_le_of_injective DFunLike.coe_injective
    _ ≤ #I := by
      rw [mk_arrow, lift_id, lift_id, mkP, mkI]
      exact (power_le_power_right mkCircle).trans (calc
        ℵ₀ ^ (𝔠 : Cardinal) ≤ 𝔠 ^ 𝔠 := power_le_power_right aleph0_le_continuum
        _ = 2 ^ 𝔠 := by
          nth_rw 1 [← two_power_aleph0]
          rw [← power_mul, aleph0_mul_continuum])

lemma finsuppCard (A B : Type) [Zero B] : #(A →₀ B) ≤ max ℵ₀ (max #A #B) := by
  have finsetCard (D : Type) : #(Finset D) ≤ max ℵ₀ #D := by
    cases finite_or_infinite D with
    | inl h => exact (Cardinal.mk_le_aleph0 (α := Finset D)).trans (le_max_left ..)
    | inr h => rw [mk_finset_of_infinite]; exact le_max_right ..
  calc
    #(A →₀ B) ≤ #(Finset (A × B)) := mk_le_of_injective (Finsupp.graph_injective A B)
    _ ≤ max ℵ₀ #(A × B) := finsetCard _
    _ ≤ max ℵ₀ (max #A #B) := by
      simp only [mk_prod, lift_id]
      let c := max ℵ₀ (max #A #B)
      have hc : ℵ₀ ≤ c := le_max_left ..
      apply max_le hc
      calc #A * #B ≤ c * c := mul_le_mul' (le_trans (le_max_left ..) (le_max_right ..)) (le_trans (le_max_right ..) (le_max_right ..))
        _ = c := Cardinal.mul_eq_self hc

lemma basisCard {F V : Type} [Field F] [AddCommGroup V] [Module F V] {ι : Type} (b : Module.Basis ι F V)
    (h : ℵ₀ < #V) (hF : #F < #V) : #ι = #V := by
  apply le_antisymm (mk_le_of_injective b.injective)
  have h1 : #V ≤ max ℵ₀ (max #ι #F) := (mk_congr b.repr.toEquiv).le.trans (finsuppCard _ _)
  rwa [le_max_iff, le_max_iff, or_iff_right (not_le.mpr h), or_iff_left (not_le.mpr hF)] at h1

lemma iso_same_size (F : Type) {A B : Type} [Field F] [AddCommGroup A] [AddCommGroup B] [Module F A] [Module F B]
    (ha : ℵ₀ < #A) (hf : #F < #A) (he : #A = #B) : Nonempty (A ≃+ B) := by
  let a := Module.Free.chooseBasis F A
  let b := Module.Free.chooseBasis F B
  have h : #(Module.Free.ChooseBasisIndex F A) = #(Module.Free.ChooseBasisIndex F B) :=
    (basisCard a ha hf).trans (he.trans (basisCard b (he ▸ ha) (he ▸ hf)).symm)
  have hs : Nonempty (Module.Free.ChooseBasisIndex F A ≃ Module.Free.ChooseBasisIndex F B) :=
    Cardinal.lift_mk_eq'.mp (congrArg Cardinal.lift.{0,0} h)
  exact ⟨(a.equiv b hs.some).toAddEquiv⟩

lemma exists_circle_p (p : ℕ) (hp : p.Prime) : ∃ x : K Circle p, x ≠ 0 := by
  let q : ℚ := 1 / (p : ℚ)
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨piQ q, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩, ?_⟩
  · rw [← map_nsmul, nsmul_eq_mul]
    change piQ ((p : ℚ) * (1 / (p : ℚ))) = 0
    rw [mul_one_div_cancel hp']
    exact (piQ_zero _).2 ⟨1, by simp⟩
  · intro h
    obtain ⟨z, hz⟩ := (piQ_zero q).1 (congrArg Subtype.val h)
    have hh : 0 < q ∧ q < 1 := by
      dsimp [q]
      have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      exact ⟨by positivity, (div_lt_one (by positivity)).2 hp1⟩
    rw [← hz] at hh
    exact (show ¬ (0 < z ∧ z < 1) by omega) ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

lemma homLower (p : ℕ) [h : Fact p.Prime] : #I ≤ #(P →+ K Circle p) := by
  have : NeZero p := ⟨h.out.ne_zero⟩
  letI : Module (ZMod p) (K Circle p) := AddSubgroup.torsionBy.zmodModule
  obtain ⟨x, hx⟩ := exists_circle_p p h.out
  let j : ZMod p →ₗ[ZMod p] K Circle p := LinearMap.toSpanSingleton _ _ x
  have hj : Function.Injective j := by
    intro a b hab
    have hh : (a - b) • x = 0 := by change j (a - b) = 0; rw [map_sub, sub_eq_zero]; exact hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hx)
  have hb : #(ℕ → ZMod p) = 𝔠 := by
    rw [mk_arrow, lift_id, lift_id, mk_nat, mk_fintype, ZMod.card]
    exact nat_power_aleph0 (by exact_mod_cast h.out.two_le)
  let b := Module.Free.chooseBasis (ZMod p) (ℕ → ZMod p)
  have hc : #(Module.Free.ChooseBasisIndex (ZMod p) (ℕ → ZMod p)) = 𝔠 := by
    rw [← hb]
    apply basisCard b
    · rw [hb]; exact aleph0_lt_continuum
    · rw [hb, mk_fintype, ZMod.card]; exact nat_lt_continuum _
  have hl : #I ≤ #((ℕ → ZMod p) →ₗ[ZMod p] ZMod p) := by
    let e : (Module.Free.ChooseBasisIndex (ZMod p) (ℕ → ZMod p) → ZMod p) ≃ₗ[ZMod p] ((ℕ → ZMod p) →ₗ[ZMod p] ZMod p) := b.constr (ZMod p)
    rw [mkI, ← mk_congr e.toEquiv, mk_arrow, lift_id, lift_id, hc]
    apply power_le_power_right
    rw [mk_fintype, ZMod.card]
    exact_mod_cast h.out.two_le
  let r : P →+ (ℕ → ZMod p) := AddMonoidHom.pi fun n => (Int.castAddHom (ZMod p)).comp (Pi.evalAddMonoidHom (fun _ : ℕ => ℤ) n)
  have hr : Function.Surjective r := by
    intro y
    choose a ha using fun i => ZMod.intCast_surjective (y i)
    exact ⟨a, funext ha⟩
  apply hl.trans
  apply mk_le_of_injective (f := fun (l : (ℕ → ZMod p) →ₗ[ZMod p] ZMod p) => j.toAddMonoidHom.comp (l.toAddMonoidHom.comp r))
  intro l m hh
  ext y
  obtain ⟨z, rfl⟩ := hr y
  exact hj (DFunLike.congr_fun hh z)

noncomputable def deltaP {A : Type} [AddCommGroup A] (d : (P →+ Circle) →+ A) (p : ℕ) : (P →+ K Circle p) →+ K A p := by
  let F : (P →+ K Circle p) →+ (P →+ Circle) := (K Circle p).subtype.compHom
  exact (d.comp F).codRestrict (K A p) (fun f => by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    change p • d (F f) = 0
    rw [← map_nsmul, ← map_nsmul]
    have h : p • f = 0 := by
      apply AddMonoidHom.ext
      intro x
      exact AddSubgroup.torsionBy.nsmul (f x)
    rw [h, map_zero, map_zero])

lemma deltaP_ker {A : Type} [AddCommGroup A] (d : (P →+ Circle) →+ A)
    (dz : ∀ f, d f = 0 ↔ ∃ g : P →+ ℚ, piQ.comp g = f)
    (p : ℕ) (hp : p ≠ 0) : #(deltaP d p).ker ≤ #(P →+ ℤ) := by
  classical
  have H (f : (deltaP d p).ker) : ∃ g : P →+ ℤ, ∀ x, (↑(f.val x) : Circle) = piQ ((g x : ℚ) / p) := by
    have hf : d ((K Circle p).subtype.comp f.val) = 0 := congrArg Subtype.val f.property
    obtain ⟨q, hq⟩ := (dz _).mp hf
    have hq' (x : P) : ∃ z : ℤ, (z : ℚ) = (p : ℚ) * q x := by
      apply (piQ_zero _).mp
      rw [← nsmul_eq_mul, map_nsmul]
      change p • (piQ.comp q) x = 0
      rw [hq]
      exact AddSubgroup.torsionBy.nsmul_iff.mp (f.val x).property
    choose a ha using hq'
    refine ⟨⟨⟨a, Int.cast_injective (α := ℚ) (by rw [ha, map_zero, mul_zero, Int.cast_zero])⟩, ?_⟩, ?_⟩
    · intro x y
      apply (Int.cast_injective (α := ℚ))
      rw [Int.cast_add, ha, ha, ha, map_add, mul_add]
    · intro x
      have hx : piQ (q x) = ↑(f.val x) := DFunLike.congr_fun hq x
      change ↑(f.val x) = piQ ((a x : ℚ) / p)
      rw [ha, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp), hx]
  choose F hF using H
  apply mk_le_of_injective (f := F)
  intro a b hab
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rw [hF a x, hF b x, hab]

lemma homCard {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) : #A ≤ #B * #f.ker := by
  apply Cardinal.mk_le_mk_mul_of_mk_preimage_le f
  intro b
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, ha⟩ := hb
    apply Cardinal.mk_le_of_injective (f := fun x : (f ⁻¹' {b} : Set A) => (⟨x.val - a, by
      have hx : f x.val = b := x.property
      change f (x.val - a) = 0
      rw [map_sub, hx, ha, sub_self]⟩ : f.ker))
    intro x y hxy
    apply Subtype.ext
    exact sub_left_injective (congrArg Subtype.val hxy)
  · have : IsEmpty (f ⁻¹' {b} : Set A) := ⟨fun x => hb ⟨x.val, x.property⟩⟩
    simp

lemma mkBigK {A : Type} [AddCommGroup A] (d : (P →+ Circle) →+ A)
    (dz : ∀ f, d f = 0 ↔ ∃ g : P →+ ℚ, piQ.comp g = f)
    (hA : #A ≤ #I) (p : ℕ) [h : Fact p.Prime] : #(K A p) = #I := by
  apply le_antisymm ((Cardinal.mk_subtype_le _).trans hA)
  have hh := (homLower p).trans (homCard (deltaP d p))
  have hk := (deltaP_ker d dz p h.out.ne_zero).trans ((mk_le_of_injective specker_small).trans_eq mkP)
  by_contra! hlt
  let c := max #(K A p) 𝔠
  have hc : ℵ₀ ≤ c := aleph0_le_continuum.trans (le_max_right ..)
  have hc' : c < #I := max_lt hlt ltI
  exact (not_le.mpr hc') (hh.trans ((mul_le_mul' (le_max_left ..) (hk.trans (le_max_right ..))).trans_eq (Cardinal.mul_eq_self hc)))

lemma mkDS (B : Type) [AddCommGroup B] (hb : #B ≤ ℵ₀) : #(DirectSum I (fun _ => B)) ≤ #I := by
  classical
  change #(Π₀ _ : I, B) ≤ #I
  rw [← mk_congr (finsuppEquivDFinsupp : (I →₀ B) ≃ (Π₀ _ : I, B))]
  exact (finsuppCard I B).trans (max_le (aleph0_lt_continuum.trans ltI).le (max_le le_rfl (hb.trans (aleph0_lt_continuum.trans ltI).le)))

lemma dsOfInj (B : Type) [AddCommGroup B] [DecidableEq I] (b : B) (hb : b ≠ 0) :
    Function.Injective fun i : I => DirectSum.of (fun _ : I => B) i b := by
  intro i j h
  by_contra hne
  have h' := congrArg (fun x : DirectSum I (fun _ => B) => x i) h
  change DFinsupp.single (β := fun _ : I => B) i b i = DFinsupp.single (β := fun _ : I => B) j b i at h'
  exact hb (by simpa [DFinsupp.single_eq_of_ne hne] using h')

lemma mkKT (p : ℕ) (hp : p.Prime) : #(K T p) = #I := by
  classical
  apply le_antisymm ((Cardinal.mk_subtype_le _).trans (mkDS Circle mkCircle))
  obtain ⟨x, hx⟩ := exists_circle_p p hp
  apply mk_le_of_injective (f := fun i : I => (⟨DirectSum.of (fun _ : I => Circle) i x.val, by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]⟩ : K T p))
  intro i j h
  exact dsOfInj Circle x.val (fun h => hx (Subtype.ext h)) (congrArg Subtype.val h)

lemma dsDiv {ι A : Type} [AddCommGroup A] [DivisibleBy A ℤ] : Nonempty (DivisibleBy (DirectSum ι (fun _ => A)) ℤ) := by
  classical
  refine ⟨divisibleByOfSMulRightSurj _ _ ?_⟩
  intro n hn x
  change ∃ y : DirectSum ι (fun _ => A), n • y = x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, smul_zero _⟩
  | of i a =>
    obtain ⟨b, hb⟩ := DivisibleBy.surjective_smul A ℤ hn a
    change n • b = a at hb
    exact ⟨DirectSum.of _ i b, by rw [← map_zsmul, hb]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [smul_add, ha, hb]⟩

lemma Ttor (x : T) : IsOfFinAddOrder x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact addOrderOf_pos_iff.mp (by simp)
  | of i a =>
    obtain ⟨q, hq⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective piQ) a
    subst a
    have hz : q.den • (DirectSum.of (fun _ : I => Circle) i (piQ q)) = 0 := by
      rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, (piQ_zero _).2 ⟨q.num, rfl⟩, map_zero]
    apply addOrderOf_pos_iff.mp
    change 0 < addOrderOf (DirectSum.of (fun _ : I => Circle) i (piQ q))
    by_contra! he
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hz
    rw [Nat.eq_zero_of_le_zero he, zero_dvd_iff] at hd
    exact q.den_nz hd
  | add x y hx hy => exact hx.add hy

lemma primMapInj (A : Type) [AddCommGroup A] [DecidableEq Nat.Primes] :
    Function.Injective (DirectSum.toAddMonoid (fun p : Nat.Primes => (K A p.val).subtype)) := by
  have hind : iSupIndep (fun p : Nat.Primes => Submodule.torsionBy ℤ A (p.val : ℤ)) := by
    apply iSupIndep_iff_supIndep.mpr
    intro s
    apply Submodule.supIndep_torsionBy
    intro p hp q hq hne
    change IsCoprime (p.val : ℤ) (q.val : ℤ)
    have hc : p.val.Coprime q.val := (Nat.coprime_primes p.property q.property).2 (fun hh => hne (Subtype.ext hh))
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hc)
  exact hind.dfinsupp_lsum_injective

lemma primExtend {A B : Type} [AddCommGroup A] [AddCommGroup B] [DivisibleBy B ℤ]
    (h : ∀ p : Nat.Primes, Nonempty (K A p.val ≃+ K B p.val)) :
    ∃ f : A →+ B, (∀ p : Nat.Primes, ∀ x : K A p.val, f x.val = (h p).some x) := by
  classical
  let i := DirectSum.toAddMonoid (fun p : Nat.Primes => (K A p.val).subtype)
  let j := DirectSum.toAddMonoid (fun p : Nat.Primes => (K B p.val).subtype.comp (h p).some.toAddMonoidHom)
  obtain ⟨f, hf⟩ := extend i (primMapInj A) j
  refine ⟨f, fun p x => ?_⟩
  have hh := DFunLike.congr_fun hf (DirectSum.of _ p x)
  change f (i (DirectSum.of _ p x)) = j (DirectSum.of _ p x) at hh
  simpa [i, j] using hh

lemma primeMultiple {A : Type} [AddCommGroup A] (x : A) (hx : x ≠ 0) (ht : IsOfFinAddOrder x) :
    ∃ p : ℕ, p.Prime ∧ ∃ n : ℕ, n • x ≠ 0 ∧ p • (n • x) = 0 := by
  have h1 : addOrderOf x ≠ 1 := by simpa using hx
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨n, hn⟩ := hd
  refine ⟨p, hp, n, ?_, ?_⟩
  · intro he
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero he
    have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr ht
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hn; omega)
    have hle := Nat.le_of_dvd hn' hdiv
    have := hp.two_le
    nlinarith
  · rw [smul_smul, ← hn, addOrderOf_nsmul_eq_zero]

lemma splitT {A : Type} [AddCommGroup A] [DivisibleBy A ℤ] [DivisibleBy T ℤ]
    (h : ∀ p : Nat.Primes, Nonempty (K T p.val ≃+ K A p.val)) :
    ∃ (f : T →+ A) (r : A →+ T), r.comp f = AddMonoidHom.id T ∧ IsAddTorsionFree r.ker := by
  obtain ⟨f, hf⟩ := primExtend h
  have hi : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hd : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨p, hp, n, hn, hnp⟩ := primeMultiple (a - b) (sub_ne_zero.mpr hne) (Ttor _)
    let y : K T p := ⟨n • (a - b), AddSubgroup.torsionBy.nsmul_iff.mpr hnp⟩
    have he : f y.val = 0 := by change f (n • (a - b)) = 0; rw [map_nsmul, hd, smul_zero]
    rw [hf ⟨p, hp⟩ y] at he
    have hy : (h ⟨p, hp⟩).some y = 0 := Subtype.ext he
    exact hn (congrArg Subtype.val ((h ⟨p,hp⟩).some.injective (hy.trans ((h ⟨p,hp⟩).some.map_zero).symm)))
  obtain ⟨r, hr⟩ := extend f hi (AddMonoidHom.id T)
  have hrt (t : T) : r (f t) = t := DFunLike.congr_fun hr t
  refine ⟨f, r, hr, AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mpr ?_⟩
  apply bot_unique
  intro x hx
  change x = 0
  by_contra hne
  obtain ⟨p, hp, n, hn, hnp⟩ := primeMultiple x hne ((AddCommGroup.mem_torsion x).mp hx)
  let y : K A p := ⟨(n • x).val, AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val hnp)⟩
  let t : K T p := (h ⟨p,hp⟩).some.symm y
  have ht : f t.val = (n • x).val := (hf ⟨p,hp⟩ t).trans (congrArg Subtype.val ((h ⟨p,hp⟩).some.apply_symm_apply y))
  have hz : r (n • x).val = 0 := (n • x : r.ker).property
  have ht0 : t.val = 0 := by rw [← hrt t.val, ht, hz]
  apply hn
  apply Subtype.ext
  change (n • x).val = 0
  rw [← ht, ht0, map_zero]

lemma rt_ker {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (r : B →+ A)
    (hr : r.comp f = AddMonoidHom.id A) : Nonempty (B ≃+ r.ker × A) := by
  have h (z : A) : r (f z) = z := DFunLike.congr_fun hr z
  refine ⟨{
    toFun := fun x => (⟨x - f (r x), by change r (x - f (r x)) = 0; simp [h]⟩, r x)
    invFun := fun x => x.1.val + f x.2
    left_inv := fun x => sub_add_cancel _ _
    right_inv := ?_
    map_add' := ?_ }⟩
  · intro x
    have hx : r x.1.val = 0 := x.1.property
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val + f x.2 - f (r (x.1.val + f x.2)) = x.1.val
      simp [hx, h]
    · change r (x.1.val + f x.2) = x.2
      simp [hx, h]
  · intro x y
    apply Prod.ext
    · apply Subtype.ext
      change x + y - f (r (x + y)) = (x - f (r x)) + (y - f (r y))
      simp only [map_add]
      abel
    · exact map_add r _ _

lemma kerDiv {A B : Type} [AddCommGroup A] [AddCommGroup B] [DivisibleBy B ℤ]
    (f : A →+ B) (r : B →+ A) (hr : r.comp f = AddMonoidHom.id A) : Nonempty (DivisibleBy r.ker ℤ) := by
  refine ⟨divisibleByOfSMulRightSurj _ _ ?_⟩
  intro n hn x
  obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul B ℤ hn x.val
  change n • y = x.val at hy
  have h (z : A) : r (f z) = z := DFunLike.congr_fun hr z
  refine ⟨⟨y - f (r y), by change r (y - f (r y)) = 0; simp [h]⟩, ?_⟩
  apply Subtype.ext
  change n • (y - f (r y)) = x.val
  rw [smul_sub, ← map_zsmul, ← map_zsmul, hy]
  have hx : r x.val = 0 := x.property
  simp [hx]

lemma freeBound {A : Type} [AddCommGroup A] (f : T →+ A) (r : A →+ T)
    (hr : r.comp f = AddMonoidHom.id T) (φ : A →+ (Nat.Primes → A)) (hφ : Function.Surjective φ)
    (hK : ∀ p : Nat.Primes, #I ≤ #(K A p.val)) : #I ≤ #r.ker := by
  classical
  have he (p : Nat.Primes) : Nonempty (I ↪ K A p.val) := (Cardinal.le_def _ _).mp (hK p)
  let a (i : I) : Nat.Primes → A := fun p => ((he p).some i).val
  choose z hz using fun i => hφ (a i)
  have hrt (u : T) : r (f u) = u := DFunLike.congr_fun hr u
  let w (i : I) : r.ker := ⟨z i - f (r (z i)), by change r (_ - _) = 0; simp [hrt]⟩
  apply mk_le_of_injective (f := w)
  intro i j hij
  by_contra hne
  have hd : z i - z j = f (r (z i) - r (z j)) := by
    have h := congrArg Subtype.val hij
    change z i - f (r (z i)) = z j - f (r (z j)) at h
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  let n := addOrderOf (r (z i) - r (z j))
  have hn : 0 < n := addOrderOf_pos_iff.mpr (Ttor _)
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (n + 1)
  let p' : Nat.Primes := ⟨p, hpr⟩
  have ht : n • (z i - z j) = 0 := by rw [hd, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hta : n • (a i p' - a j p') = 0 := by
    have h := congrFun (congrArg φ ht) p'
    simpa only [map_nsmul, map_sub, hz, Pi.smul_apply, Pi.sub_apply, map_zero, Pi.zero_apply] using h
  have hdiff : a i p' - a j p' ≠ 0 := by
    intro h
    exact hne ((he p').some.injective (Subtype.ext (sub_eq_zero.mp h)))
  have hpd : p • (a i p' - a j p') = 0 := by
    rw [smul_sub, AddSubgroup.torsionBy.nsmul_iff.mp ((he p').some i).property,
      AddSubgroup.torsionBy.nsmul_iff.mp ((he p').some j).property, sub_zero]
  have horder : addOrderOf (a i p' - a j p') = p :=
    ((Nat.dvd_prime hpr).mp (addOrderOf_dvd_of_nsmul_eq_zero hpd)).resolve_left (by simpa using hdiff)
  have hl := addOrderOf_dvd_of_nsmul_eq_zero hta
  rw [horder] at hl
  have := Nat.le_of_dvd hn hl
  omega

lemma hullEquiv (A : Type) [AddCommGroup A] [IsAddTorsionFree A] [DivisibleBy A ℤ] : Nonempty (A ≃+ DivisibleHull A) := by
  refine ⟨AddEquiv.ofBijective (DivisibleHull.coeAddMonoidHom A) ⟨DivisibleHull.coe_injective, ?_⟩⟩
  intro x
  induction x using DivisibleHull.ind with
  | mk a d =>
    have : DivisibleBy A ℕ := AddGroup.divisibleByNatOfDivisibleByInt A
    obtain ⟨b, hb⟩ := DivisibleBy.surjective_smul A ℕ (PNat.ne_zero d) a
    exact ⟨b, DivisibleHull.mk_eq_mk_iff_smul_eq_smul.mpr (by simpa using hb)⟩

end OMA.Mo130836

open OMA.Mo130836

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_130836.main := by
  classical
  change Nonempty (E1 ≃+ R × T)
  letI : HasExt.{0} AddCommGrpCat.{0} := Sm
  suffices h : Nonempty (E P ≃+ R × T) from ⟨shrinkE.trans h.some⟩
  letI : DivisibleBy (E P) ℤ := extDiv
  letI : DivisibleBy T ℤ := dsDiv.some
  have hE : #(E P) ≤ #I := (mk_le_of_surjective (delta_surj P)).trans upperBound
  have hk (p : Nat.Primes) : #(K (E P) p.val) = #I := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact mkBigK (delta P) (delta_zero P) hE p.val
  have he (p : Nat.Primes) : Nonempty (K T p.val ≃+ K (E P) p.val) := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    letI : Module (ZMod p.val) (K T p.val) := AddSubgroup.torsionBy.zmodModule
    letI : Module (ZMod p.val) (K (E P) p.val) := AddSubgroup.torsionBy.zmodModule
    apply iso_same_size (ZMod p.val)
    · rw [mkKT _ p.property]; exact aleph0_lt_continuum.trans ltI
    · rw [mkKT _ p.property, mk_fintype, ZMod.card]; exact (nat_lt_continuum _).trans ltI
    · rw [mkKT _ p.property, hk]
  obtain ⟨f, r, hr, hfree⟩ := splitT he
  letI : IsAddTorsionFree r.ker := hfree
  letI : DivisibleBy r.ker ℤ := (kerDiv f r hr).some
  obtain ⟨φ, hφ⟩ := extProduct
  have hker : #r.ker = #I := le_antisymm ((Cardinal.mk_subtype_le _).trans hE) (freeBound f r hr φ hφ (fun p => (hk p).ge))
  obtain ⟨e⟩ := hullEquiv r.ker
  have hV : #(DivisibleHull r.ker) = #I := (mk_congr e.toEquiv).symm.trans hker
  have hR : #R = #I := le_antisymm (mkDS ℚ (by simp)) (mk_le_of_injective (dsOfInj ℚ 1 one_ne_zero))
  obtain ⟨b⟩ : Nonempty (DivisibleHull r.ker ≃+ R) := by
    apply iso_same_size ℚ
    · rw [hV]; exact aleph0_lt_continuum.trans ltI
    · rw [hV]; exact (Cardinal.mk_le_aleph0 (α := ℚ)).trans_lt (aleph0_lt_continuum.trans ltI)
    · rw [hV, hR]
  exact ⟨(rt_ker f r hr).some.trans ((e.trans b).prodCongr (AddEquiv.refl T))⟩