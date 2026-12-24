import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1

namespace CohenLenstraSurjCount

private lemma ofAdd_pow {N : ℕ} (a : ZMod N) (n : ℕ) :
    (Multiplicative.ofAdd a) ^ n = Multiplicative.ofAdd (n • a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, succ_nsmul]; rfl

private lemma hasEnoughRoots_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

private lemma card_surj_eq_card_inj (A B : Type) [CommGroup A] [Finite A]
    [CommGroup B] [Finite B] :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {g : B →* A // Function.Injective g} := by
  classical
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero (Monoid.exponent B) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) := hasEnoughRoots_complex (Monoid.exponent A)
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent B) := hasEnoughRoots_complex (Monoid.exponent B)
  let eA₂ : ((A →* ℂˣ) →* ℂˣ) ≃* A := CommGroup.monoidHomMonoidHomEquiv A ℂ
  let eB₂ : ((B →* ℂˣ) →* ℂˣ) ≃* B := CommGroup.monoidHomMonoidHomEquiv B ℂ
  let dual (f : A →* B) : (B →* ℂˣ) →* (A →* ℂˣ) :=
    { toFun := fun χ => χ.comp f
      map_one' := by ext a; simp
      map_mul' := fun χ₁ χ₂ => by ext a; simp }
  let undual (φ : (B →* ℂˣ) →* (A →* ℂˣ)) : A →* B :=
    { toFun := fun a => eB₂ ((eA₂.symm a).comp φ)
      map_one' := by
        have h : (eA₂.symm (1 : A)).comp φ = 1 := by ext χ; simp [eA₂]
        rw [h, map_one]
      map_mul' := fun a₁ a₂ => by
        rw [← map_mul]
        congr 1
        ext χ
        simp [eA₂] }
  have hleft : ∀ f : A →* B, undual (dual f) = f := by
    intro f
    ext a
    change eB₂ ((eA₂.symm a).comp (dual f)) = f a
    have h : (eA₂.symm a).comp (dual f) = eB₂.symm (f a) := by
      ext χ
      simp [eA₂, eB₂, dual]
    rw [h, MulEquiv.apply_symm_apply]
  have hright : ∀ φ : (B →* ℂˣ) →* (A →* ℂˣ), dual (undual φ) = φ := by
    intro φ
    apply MonoidHom.ext
    intro χ
    apply MonoidHom.ext
    intro a
    change χ (eB₂ ((eA₂.symm a).comp φ)) = φ χ a
    have h := CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply (G := B) (M := ℂ)
      (eB₂ ((eA₂.symm a).comp φ)) χ
    rw [MulEquiv.symm_apply_apply] at h
    exact h.symm.trans (by simp [eA₂])
  have hsurj_iff : ∀ f : A →* B, Function.Surjective f ↔ Function.Injective (dual f) := by
    intro f
    constructor
    · intro hf χ₁ χ₂ hχ
      apply MonoidHom.ext
      intro b
      obtain ⟨a, rfl⟩ := hf b
      exact DFunLike.congr_fun hχ a
    · intro hinj b
      suffices b ∈ f.range by exact this
      rw [← CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) f.range b]
      intro χ hχ
      have hcomp : dual f χ = dual f 1 := by
        apply MonoidHom.ext
        intro a
        exact hχ (f a) ⟨a, rfl⟩
      have hχ1 : χ = 1 := hinj hcomp
      rw [hχ1]
      rfl
  let eDual : {f : A →* B // Function.Surjective f} ≃
      {φ : (B →* ℂˣ) →* (A →* ℂˣ) // Function.Injective φ} :=
    { toFun := fun f => ⟨dual f.1, (hsurj_iff f.1).mp f.2⟩
      invFun := fun φ => ⟨undual φ.1, (hsurj_iff (undual φ.1)).mpr (by rw [hright]; exact φ.2)⟩
      left_inv := fun f => Subtype.ext (hleft f.1)
      right_inv := fun φ => Subtype.ext (hright φ.1) }
  let eA : (A →* ℂˣ) ≃* A := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some
  let eB : (B →* ℂˣ) ≃* B := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B ℂ).some
  let eConj : {φ : (B →* ℂˣ) →* (A →* ℂˣ) // Function.Injective φ} ≃
      {g : B →* A // Function.Injective g} :=
    { toFun := fun φ => ⟨(eA : (A →* ℂˣ) ≃* A).toMonoidHom.comp (φ.1.comp (eB.symm : B ≃* (B →* ℂˣ)).toMonoidHom),
        fun x y h => eB.symm.injective (φ.2 (eA.injective (by simpa using h)))⟩
      invFun := fun g => ⟨(eA.symm : A ≃* (A →* ℂˣ)).toMonoidHom.comp (g.1.comp (eB : (B →* ℂˣ) ≃* B).toMonoidHom),
        fun x y h => eB.injective (g.2 (eA.symm.injective (by simpa using h)))⟩
      left_inv := fun φ => by
        apply Subtype.ext
        ext χ
        simp
      right_inv := fun g => by
        apply Subtype.ext
        ext b
        simp }
  exact Nat.card_congr (eDual.trans eConj)

private lemma exists_antitone_decomp {p : ℕ} [Fact p.Prime]
    (B : Type) [CommGroup B] [Finite B] (hpB : IsPGroup p B) :
    ∃ (k : ℕ) (e : Fin k → ℕ), Antitone e ∧
      Nonempty (B ≃* ((i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1))))) := by
  classical
  obtain ⟨ι, hι, n, hn1, ⟨e0⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  have hpow : ∀ i : ι, ∃ m : ℕ, n i = p ^ (m + 1) := by
    intro i
    let x : B := e0.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hord : orderOf x = n i := by
      dsimp only [x]
      rw [MulEquiv.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf]
      exact ZMod.addOrderOf_one (n i)
    obtain ⟨r, hr⟩ := hpB.exists_orderOf_eq_pow x
    rw [hord] at hr
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hr
      have := hn1 i
      omega
    exact ⟨r - 1, by rw [hr, show r - 1 + 1 = r by omega]⟩
  choose m hm using hpow
  let k : ℕ := Fintype.card ι
  let eqI : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let m0 : Fin k → ℕ := fun i => m (eqI i)
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i => OrderDual.toDual (m0 i))
  let e : Fin k → ℕ := fun i => m0 (σ i)
  have he_anti : Antitone e := by
    intro i j hij
    have hmono := Tuple.monotone_sort (fun r : Fin k => OrderDual.toDual (m0 r)) hij
    exact hmono
  let τ : Fin k ≃ ι := σ.trans eqI
  have hntau : ∀ i : Fin k, n (τ i) = p ^ (e i + 1) := fun i => hm (τ i)
  let e1 : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : Fin k) → Multiplicative (ZMod (n (τ i)))) :=
    { Equiv.piCongrLeft' (fun i : ι => Multiplicative (ZMod (n i))) τ.symm with
      map_mul' := fun _ _ => rfl }
  let e2 : ((i : Fin k) → Multiplicative (ZMod (n (τ i)))) ≃*
      ((i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1)))) :=
    MulEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (hntau i)).toAddEquiv.toMultiplicative
  exact ⟨k, e, he_anti, ⟨e0.trans (e1.trans e2)⟩⟩

private lemma zmod_p_torsion_card {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Nat.card (powMonoidHom p :
      Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ (m + 1)))).ker = p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ : Fin p → (powMonoidHom p :
      Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ (m + 1)))).ker :=
    fun r => ⟨Multiplicative.ofAdd ((r.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))), by
      change (Multiplicative.ofAdd ((r.val * p ^ m : ℕ) : ZMod (p ^ (m + 1)))) ^ p = 1
      rw [ofAdd_pow, nsmul_eq_mul, ← Nat.cast_mul]
      have hdvd : p ^ (m + 1) ∣ p * (r.val * p ^ m) := by
        refine ⟨r.val, ?_⟩
        rw [pow_succ]
        ring
      have hz : ((p * (r.val * p ^ m) : ℕ) : ZMod (p ^ (m + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hz]
      rfl⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hval := congrArg (fun x => (Multiplicative.toAdd x.1).val) hab
      change ((a.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))).val =
        ((b.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))).val at hval
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      have ha : a.val * p ^ m < p ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right a.isLt (pow_pos hp.pos m)
      have hb : b.val * p ^ m < p ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right b.isLt (pow_pos hp.pos m)
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) hval)
    · rintro ⟨x, hx⟩
      change x ^ p = 1 at hx
      let v : ℕ := (Multiplicative.toAdd x).val
      have hv_lt : v < p ^ (m + 1) := ZMod.val_lt _
      have hv_eq : Multiplicative.ofAdd (v : ZMod (p ^ (m + 1))) = x := by
        simp [v]
      have h0 : ((p * v : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
        have h1 : Multiplicative.ofAdd ((p * v : ℕ) : ZMod (p ^ (m + 1))) = 1 := by
          rw [Nat.cast_mul, ← nsmul_eq_mul, ← ofAdd_pow, hv_eq]
          exact hx
        exact h1
      have hdvd : p ^ (m + 1) ∣ p * v := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd' : p ^ m ∣ v := by
        rw [pow_succ'] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
      obtain ⟨r, hr⟩ := hdvd'
      have hr_lt : r < p := by
        by_contra hge
        have : p ^ (m + 1) ≤ p ^ m * r := by
          rw [pow_succ]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      dsimp only [φ]
      rw [mul_comm r (p ^ m), ← hr, hv_eq]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma pi_p_torsion_card {p k : ℕ} [Fact p.Prime] (e : Fin k → ℕ) :
    let B := (i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1)))
    Nat.card (powMonoidHom p : B →* B).ker = p ^ k := by
  intro B
  let eEquiv : (powMonoidHom p : B →* B).ker ≃
      ((i : Fin k) → (powMonoidHom p :
        Multiplicative (ZMod (p ^ (e i + 1))) →* Multiplicative (ZMod (p ^ (e i + 1)))).ker) :=
    { toFun := fun x i => ⟨x.1 i, by
        have hx := congrFun x.2 i
        exact hx⟩
      invFun := fun f => ⟨fun i => (f i).1, by
        funext i
        exact (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eEquiv, Nat.card_pi]
  simp_rw [zmod_p_torsion_card]
  simp

private lemma pi_p_torsion_mem_pow {p k m : ℕ} [Fact p.Prime] (e : Fin k → ℕ)
    (hle : ∀ i : Fin k, m ≤ e i)
    (y : (i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1))))
    (hy : y ^ p = 1) :
    ∃ w : (i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1))),
      w ^ (p ^ (m + 1)) = 1 ∧ w ^ (p ^ m) = y := by
  have hp : p.Prime := Fact.out
  have hcoord : ∀ i : Fin k,
      ∃ wi : Multiplicative (ZMod (p ^ (e i + 1))),
        wi ^ (p ^ (m + 1)) = 1 ∧ wi ^ (p ^ m) = y i := by
    intro i
    have : NeZero (p ^ (e i + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let v : ℕ := (Multiplicative.toAdd (y i)).val
    have hv_eq : Multiplicative.ofAdd (v : ZMod (p ^ (e i + 1))) = y i := by simp [v]
    have hyi : (y i) ^ p = 1 := congrFun hy i
    have h0 : ((p * v : ℕ) : ZMod (p ^ (e i + 1))) = 0 := by
      have h1 : Multiplicative.ofAdd ((p * v : ℕ) : ZMod (p ^ (e i + 1))) = 1 := by
        rw [Nat.cast_mul, ← nsmul_eq_mul, ← ofAdd_pow, hv_eq]
        exact hyi
      exact h1
    have hdvd : p ^ (e i + 1) ∣ p * v := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd' : p ^ (e i) ∣ v := by
      rw [pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    obtain ⟨r, hr⟩ := hdvd'
    let d := e i - m
    let wi : Multiplicative (ZMod (p ^ (e i + 1))) :=
      Multiplicative.ofAdd ((p ^ d * r : ℕ) : ZMod (p ^ (e i + 1)))
    have hpm_wi : wi ^ (p ^ m) = y i := by
      dsimp only [wi]
      rw [ofAdd_pow, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add,
        show m + d = e i by have := hle i; omega, ← hr, hv_eq]
    refine ⟨wi, ?_, hpm_wi⟩
    calc
      wi ^ (p ^ (m + 1)) = wi ^ (p ^ m * p) := congrArg (wi ^ ·) (pow_succ p m)
      _ = (wi ^ (p ^ m)) ^ p := pow_mul wi (p ^ m) p
      _ = (y i) ^ p := congrArg (· ^ p) hpm_wi
      _ = 1 := hyi
  choose w hw using hcoord
  exact ⟨w, funext fun i => (hw i).1, funext fun i => (hw i).2⟩

private lemma card_inj_pi_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∀ (e : Fin k → ℕ), Antitone e →
    ∀ (A : Type) [CommGroup A] [Finite A],
      let B := (i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1)))
      let T (j : ℕ) := Nat.card (powMonoidHom (p ^ j) : A →* A).ker
      Nat.card {g : B →* A // Function.Injective g} =
        ∏ i : Fin k, (T (e i + 1) - p ^ (i : ℕ) * T (e i)) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    intro e _ A _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    let : Unique {g : ((i : Fin 0) → Multiplicative (ZMod (p ^ (e i + 1)))) →* A //
        Function.Injective g} :=
      { default := ⟨1, fun x y _ => funext fun i => Fin.elim0 i⟩
        uniq := fun g => Subtype.ext (by
          apply MonoidHom.ext
          intro x
          have hx : x = 1 := funext fun i => Fin.elim0 i
          rw [hx, map_one]
          rfl) }
    exact Nat.card_unique
  | succ k ih =>
    intro e he A _ _
    classical
    let e' : Fin k → ℕ := fun i => e i.castSucc
    let m : ℕ := e (Fin.last k)
    have he'_anti : Antitone e' := fun i j hij => he hij
    have hm_le : ∀ i : Fin k, m ≤ e' i := fun i => he (Fin.le_last i.castSucc)
    let Bk := (i : Fin k) → Multiplicative (ZMod (p ^ (e' i + 1)))
    let C := Multiplicative (ZMod (p ^ (m + 1)))
    let B := (i : Fin (k + 1)) → Multiplicative (ZMod (p ^ (e i + 1)))
    let T (j : ℕ) := Nat.card (powMonoidHom (p ^ j) : A →* A).ker
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let splitB : B ≃* Bk × C :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last k))
        invFun := fun p => Fin.lastCases p.2 p.1
        left_inv := fun x => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext i
          · simp
          · simp
        map_mul' := fun x y => rfl }
    let homEquiv : (B →* A) ≃ (Bk →* A) × (powMonoidHom (p ^ (m + 1)) : A →* A).ker :=
      { toFun := fun g =>
          let g' := g.comp splitB.symm.toMonoidHom
          (g'.comp (MonoidHom.inl Bk C),
           ⟨g' (1, Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1)))), by
             change g' (1, Multiplicative.ofAdd 1) ^ (p ^ (m + 1)) = 1
             rw [← map_pow]
             have h1 : ((1 : Bk), Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1)))) ^ (p ^ (m + 1)) = 1 := by
               ext i
               · simp
               · change Multiplicative.ofAdd ((p ^ (m + 1) : ℕ) • (1 : ZMod (p ^ (m + 1)))) = 1
                 simp
             rw [h1, map_one]⟩)
        invFun := fun pa =>
          let fC : C →* A :=
            { toFun := fun c => pa.2.1 ^ (Multiplicative.toAdd c).val
              map_one' := by simp
              map_mul' := fun x y => by
                change pa.2.1 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
                  pa.2.1 ^ (Multiplicative.toAdd x).val * pa.2.1 ^ (Multiplicative.toAdd y).val
                rw [← pow_add, ZMod.val_add]
                have hord : pa.2.1 ^ (p ^ (m + 1)) = 1 := pa.2.2
                have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) (p ^ (m + 1))
                conv_rhs => rw [← hdiv, pow_add, pow_mul, hord, one_pow, one_mul] }
          (pa.1.coprod fC).comp splitB.toMonoidHom
        left_inv := fun g => by
          apply MonoidHom.ext
          intro x
          have hx : splitB x = ((fun i : Fin k => x i.castSucc), x (Fin.last k)) := rfl
          change g (splitB.symm (fun i => x i.castSucc, 1)) *
            (g (splitB.symm (1, Multiplicative.ofAdd 1))) ^ (Multiplicative.toAdd (x (Fin.last k))).val = g x
          rw [← map_pow, ← map_mul]
          congr 1
          apply splitB.injective
          rw [map_mul, map_pow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hx]
          apply Prod.ext
          · simp
          · change (1 : C) * (Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1)))) ^
              (Multiplicative.toAdd (x (Fin.last k))).val = x (Fin.last k)
            rw [one_mul, ofAdd_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
            rfl
        right_inv := fun pa => by
          apply Prod.ext
          · apply MonoidHom.ext
            intro y
            change (pa.1.coprod _ (splitB (splitB.symm (y, 1)))) = pa.1 y
            rw [MulEquiv.apply_symm_apply]
            simp
          · apply Subtype.ext
            change (pa.1.coprod _ (splitB (splitB.symm (1, Multiplicative.ofAdd 1)))) = pa.2.1
            rw [MulEquiv.apply_symm_apply]
            change pa.1 1 * pa.2.1 ^ (1 : ZMod (p ^ (m + 1))).val = pa.2.1
            have h1lt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
            have : Fact (1 < p ^ (m + 1)) := ⟨h1lt⟩
            rw [map_one, one_mul, ZMod.val_one, pow_one] }
    have hinj_iff : ∀ g : B →* A,
        Function.Injective g ↔
          Function.Injective (homEquiv g).1 ∧ ((homEquiv g).2.1 ^ (p ^ m)) ∉ (homEquiv g).1.range := by
      intro g
      let g0 := (homEquiv g).1
      let a := (homEquiv g).2
      have hg_eval : ∀ (y : Bk) (r : ℕ),
          g (splitB.symm (y, Multiplicative.ofAdd (r : ZMod (p ^ (m + 1))))) = g0 y * a.1 ^ r := by
        intro y r
        have h1 : (y, Multiplicative.ofAdd (r : ZMod (p ^ (m + 1)))) =
            (y, 1) * ((1 : Bk), Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1)))) ^ r := by
          apply Prod.ext
          · simp
          · change Multiplicative.ofAdd (r : ZMod (p ^ (m + 1))) =
              1 * (Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1)))) ^ r
            rw [one_mul, ofAdd_pow, nsmul_eq_mul, mul_one]
        rw [h1, map_mul, map_mul, map_pow, map_pow]
        rfl
      constructor
      · intro hginj
        refine ⟨?_, ?_⟩
        · intro y1 y2 hy
          have h := hginj (a₁ := splitB.symm (y1, 1)) (a₂ := splitB.symm (y2, 1)) hy
          have h' := congrArg Prod.fst (splitB.symm.injective h)
          exact h'
        · rintro ⟨y, hy⟩
          have heq : g (splitB.symm (y⁻¹, Multiplicative.ofAdd ((p ^ m : ℕ) : ZMod (p ^ (m + 1))))) = g 1 := by
            rw [hg_eval, map_inv, map_one, hy, inv_mul_cancel]
          have h1 : (y⁻¹, Multiplicative.ofAdd ((p ^ m : ℕ) : ZMod (p ^ (m + 1)))) = (1, 1) := by
            apply splitB.symm.injective
            apply hginj
            rw [heq]
            change g 1 = g (splitB.symm 1)
            rw [map_one splitB.symm]
          have h2 := congrArg Prod.snd h1
          have hzero : ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) = 0 := h2
          have hdvd : p ^ (m + 1) ∣ p ^ m := (ZMod.natCast_eq_zero_iff _ _).mp hzero
          have hle := Nat.le_of_dvd (pow_pos hp.pos m) hdvd
          have hlt : p ^ m < p ^ (m + 1) := by
            rw [pow_succ]
            have := pow_pos hp.pos m
            have := hp.two_le
            nlinarith
          omega
      · rintro ⟨hg0, ha_not⟩
        rw [injective_iff_map_eq_one]
        intro x hx
        rcases hsplit : splitB x with ⟨y, c⟩
        have hxs : x = splitB.symm (y, c) := by rw [← hsplit, MulEquiv.symm_apply_apply]
        let r : ℕ := (Multiplicative.toAdd c).val
        have hr_lt : r < p ^ (m + 1) := ZMod.val_lt _
        have hc : c = Multiplicative.ofAdd (r : ZMod (p ^ (m + 1))) := by simp [r]
        rw [hxs, hc, hg_eval] at hx
        by_cases hr0 : r = 0
        · have hc1 : c = 1 := by rw [hc, hr0, Nat.cast_zero]; rfl
          rw [hr0, pow_zero, mul_one] at hx
          have hy1 : y = 1 := hg0 (hx.trans (map_one g0).symm)
          rw [hxs, hy1, hc1]
          exact map_one splitB.symm
        · exfalso
          let s : ℕ := padicValNat p r
          have hs_dvd : p ^ s ∣ r := pow_padicValNat_dvd
          obtain ⟨u, hu⟩ := hs_dvd
          have hu_ndvd : ¬ p ∣ u := by
            intro hpu
            have h1 : p ^ (s + 1) ∣ r := by
              rw [hu, pow_succ]
              exact mul_dvd_mul_left (p ^ s) hpu
            have hle : s + 1 ≤ padicValNat p r :=
              (padicValNat_dvd_iff_le hr0).mp h1
            omega
          have hs_le : s ≤ m := by
            by_contra hgt
            have hdvd : p ^ (m + 1) ∣ r := (Nat.pow_dvd_pow p (by omega)).trans (hu ▸ dvd_mul_right _ _)
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd
            omega
          have hpow_eq : g0 (y ^ (p ^ (m - s))) * (a.1 ^ (p ^ m)) ^ u = 1 := by
            have h1 := congrArg (fun z : A => z ^ (p ^ (m - s))) hx
            simp only [mul_pow, one_pow] at h1
            rw [← map_pow, ← pow_mul] at h1
            have hexp : r * p ^ (m - s) = p ^ m * u := by
              rw [hu]
              calc
                p ^ s * u * p ^ (m - s) = (p ^ s * p ^ (m - s)) * u := by ring
                _ = p ^ (s + (m - s)) * u := by rw [pow_add]
                _ = p ^ m * u := by rw [Nat.add_sub_of_le hs_le]
            rw [hexp, pow_mul] at h1
            exact h1
          have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hu_ndvd).symm
          have hord_ap : (a.1 ^ (p ^ m)) ^ p = 1 := by
            rw [← pow_mul, ← pow_succ]
            exact a.2
          have hex_bez : ∃ v : ℕ, u * v % p = 1 := by
            have hu0 : (u : ZMod p) ≠ 0 := fun h => hu_ndvd ((ZMod.natCast_eq_zero_iff u p).mp h)
            refine ⟨((u : ZMod p)⁻¹).val, ?_⟩
            have h1 : ((u * ((u : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hu0]
            have h2 := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_one] at h2
            exact h2
          obtain ⟨v, hv⟩ := hex_bez
          have hmem_u : (a.1 ^ (p ^ m)) ^ u ∈ g0.range :=
            ⟨(y ^ (p ^ (m - s)))⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hpow_eq).symm⟩
          let q := u * v / p
          have hdiv_uv : u * v = p * q + 1 := by
            have := Nat.div_add_mod (u * v) p
            dsimp only [q]
            omega
          have ha_pow_eq : a.1 ^ (p ^ m) = ((a.1 ^ (p ^ m)) ^ u) ^ v := by
            symm
            calc
              ((a.1 ^ (p ^ m)) ^ u) ^ v = (a.1 ^ (p ^ m)) ^ (u * v) := by rw [← pow_mul]
              _ = (a.1 ^ (p ^ m)) ^ (p * q + 1) := by rw [hdiv_uv]
              _ = ((a.1 ^ (p ^ m)) ^ p) ^ q * (a.1 ^ (p ^ m)) := by rw [pow_succ, pow_mul]
              _ = a.1 ^ (p ^ m) := by rw [hord_ap, one_pow, one_mul]
          rw [ha_pow_eq] at ha_not
          exact ha_not (Subgroup.pow_mem _ hmem_u v)
    let goodA (g0 : {g : Bk →* A // Function.Injective g}) :=
      {a : (powMonoidHom (p ^ (m + 1)) : A →* A).ker // a.1 ^ (p ^ m) ∉ g0.1.range}
    have hfiber : ∀ g0 : {g : Bk →* A // Function.Injective g},
        Nat.card (goodA g0) = T (m + 1) - p ^ k * T m := by
      intro g0
      let K1 := (powMonoidHom (p ^ (m + 1)) : A →* A).ker
      let K0 := (powMonoidHom (p ^ m) : A →* A).ker
      let Kp := (powMonoidHom p : A →* A).ker
      let φ : K1 →* Kp :=
        { toFun := fun a => ⟨a.1 ^ (p ^ m), by
            change (a.1 ^ (p ^ m)) ^ p = 1
            rw [← pow_mul, ← pow_succ]
            exact a.2⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (mul_pow x.1 y.1 (p ^ m)) }
      let badSub : Subgroup K1 := (g0.1.range.comap Kp.subtype).comap φ
      have hbad_eq : ∀ a : K1, a ∈ badSub ↔ a.1 ^ (p ^ m) ∈ g0.1.range := fun _ => Iff.rfl
      let S : Subgroup Kp := g0.1.range.comap Kp.subtype
      have hS_card : Nat.card S = p ^ k := by
        let eS : (powMonoidHom p : Bk →* Bk).ker ≃* S :=
          { toFun := fun y => ⟨⟨g0.1 y.1, by
              change g0.1 y.1 ^ p = 1
              rw [← map_pow]
              have hy : y.1 ^ p = 1 := y.2
              rw [hy, map_one]⟩, ⟨y.1, rfl⟩⟩
            invFun := fun s => ⟨Classical.choose s.2, by
              change (Classical.choose s.2) ^ p = 1
              apply g0.2
              rw [map_pow, Classical.choose_spec s.2, map_one]
              exact s.1.2⟩
            left_inv := fun y => Subtype.ext (g0.2 (Classical.choose_spec (⟨y.1, rfl⟩ : g0.1 y.1 ∈ g0.1.range)))
            right_inv := fun s => Subtype.ext (Subtype.ext (Classical.choose_spec s.2))
            map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul g0.1 x.1 y.1)) }
        rw [← Nat.card_congr eS.toEquiv]
        exact pi_p_torsion_card e'
      have hker_card : Nat.card φ.ker = T m := by
        let eK : φ.ker ≃* K0 :=
          { toFun := fun x => ⟨x.1.1, by
              have hx : φ x.1 = 1 := x.2
              exact congrArg Subtype.val hx⟩
            invFun := fun x => ⟨⟨x.1, by
              change x.1 ^ (p ^ (m + 1)) = 1
              rw [pow_succ, pow_mul]
              have hx : x.1 ^ (p ^ m) = 1 := x.2
              rw [hx, one_pow]⟩, Subtype.ext x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        exact Nat.card_congr eK.toEquiv
      let ψ : badSub →* S :=
        { toFun := fun a => ⟨φ a.1, a.2⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨⟨z, hz⟩, ⟨y, hy⟩⟩
        have hyp : y ^ p = 1 := by
          apply g0.2
          rw [map_pow, hy, map_one]
          exact hz
        obtain ⟨w, hwm1, hwm⟩ := pi_p_torsion_mem_pow e' hm_le y hyp
        let a : K1 := ⟨g0.1 w, by change g0.1 w ^ (p ^ (m + 1)) = 1; rw [← map_pow, hwm1, map_one]⟩
        have ha_bad : a ∈ badSub := by
          change g0.1 w ^ (p ^ m) ∈ g0.1.range
          rw [← map_pow, hwm]
          exact ⟨y, rfl⟩
        refine ⟨⟨a, ha_bad⟩, Subtype.ext (Subtype.ext ?_)⟩
        change g0.1 w ^ (p ^ m) = z
        rw [← map_pow, hwm, hy]
        rfl
      have hψ_ker : Nat.card ψ.ker = Nat.card φ.ker := by
        let eKer : ψ.ker ≃* φ.ker :=
          { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            invFun := fun x => ⟨⟨x.1, by
              change (φ x.1).1 ∈ g0.1.range
              have hx : φ x.1 = 1 := x.2
              rw [hx]
              exact g0.1.range.one_mem⟩, Subtype.ext x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        exact Nat.card_congr eKer.toEquiv
      have hbad_card : Nat.card badSub = p ^ k * T m := by
        have hquot := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
        rw [hquot, hS_card, hψ_ker, hker_card] at hlag
        exact hlag
      have hsum : Nat.card (goodA g0) + Nat.card badSub = Nat.card K1 := by
        let eSum : goodA g0 ⊕ badSub ≃ K1 :=
          { toFun := Sum.elim Subtype.val Subtype.val
            invFun := fun a => if h : a ∈ badSub then Sum.inr ⟨a, h⟩ else Sum.inl ⟨a, h⟩
            left_inv := by
              rintro (⟨a, ha⟩ | ⟨a, ha⟩)
              · simp [ha, hbad_eq]
              · simp [ha]
            right_inv := fun a => by
              by_cases h : a ∈ badSub <;> simp [h] }
        have := Nat.card_congr eSum
        rw [Nat.card_sum] at this
        exact this
      change Nat.card (goodA g0) = Nat.card K1 - p ^ k * T m
      omega
    have heq_goodA : ∀ {g1 g2 : {g : Bk →* A // Function.Injective g}}
        (_ : g1 = g2) (x : goodA g1) (y : goodA g2), x.1 = y.1 → HEq x y := by
      rintro g1 _ rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy
      subst hxy
      rfl
    let eTotal : {g : B →* A // Function.Injective g} ≃
        Σ g0 : {g : Bk →* A // Function.Injective g}, goodA g0 :=
      { toFun := fun g =>
          have h := (hinj_iff g.1).mp g.2
          ⟨⟨(homEquiv g.1).1, h.1⟩, ⟨(homEquiv g.1).2, h.2⟩⟩
        invFun := fun p =>
          ⟨homEquiv.symm (p.1.1, p.2.1),
            (hinj_iff _).mpr (by rw [Equiv.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩)⟩
        left_inv := fun g => Subtype.ext (by simp)
        right_inv := fun p => by
          rcases p with ⟨⟨g0, hg0⟩, ⟨a, ha⟩⟩
          apply Sigma.ext
          · exact Subtype.ext (congrArg Prod.fst (Equiv.apply_symm_apply homEquiv (g0, a)))
          · apply heq_goodA (Subtype.ext (congrArg Prod.fst (Equiv.apply_symm_apply homEquiv (g0, a))))
            exact congrArg Prod.snd (Equiv.apply_symm_apply homEquiv (g0, a)) }
    change Nat.card {g : B →* A // Function.Injective g} =
      ∏ i : Fin (k + 1), (T (e i + 1) - p ^ (i : ℕ) * T (e i))
    have : Finite (Bk →* A) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let : Fintype {g : Bk →* A // Function.Injective g} := Fintype.ofFinite _
    rw [Nat.card_congr eTotal, Nat.card_sigma]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, ih e' he'_anti A]
    rw [Fin.prod_univ_castSucc]
    rfl

end CohenLenstraSurjCount

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1.H2 := by
  intro p _ _ B hB hpB
  obtain ⟨k, e, he, ⟨eB⟩⟩ := CohenLenstraSurjCount.exists_antitone_decomp (p := p) B hpB
  refine ⟨k, e, he, ?_⟩
  intro A _ _
  rw [CohenLenstraSurjCount.card_surj_eq_card_inj A B]
  let eInj : {g : B →* A // Function.Injective g} ≃
      {g : ((i : Fin k) → Multiplicative (ZMod (p ^ (e i + 1)))) →* A // Function.Injective g} :=
    { toFun := fun g => ⟨g.1.comp eB.symm.toMonoidHom, g.2.comp eB.symm.injective⟩
      invFun := fun g => ⟨g.1.comp eB.toMonoidHom, g.2.comp eB.injective⟩
      left_inv := fun g => Subtype.ext (by ext b; simp)
      right_inv := fun g => Subtype.ext (by ext b; simp) }
  rw [Nat.card_congr eInj]
  exact CohenLenstraSurjCount.card_inj_pi_zmod k e he A
