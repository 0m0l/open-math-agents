import OMAStatements.S_mo_269329

/-!
The pullback construction was suggested by nfdc23 in the source discussion.
Here it is equipped with divided powers, proved complete, and used to prove
existence and uniqueness of the morphism from the reduced initial thickening.
-/

namespace OMA.S_mo_269329

universe u

open Ideal DividedPowers

noncomputable section

variable {Λ A B R Q : Type u} [CommRing Λ] [CommRing A] [CommRing B]
  [CommRing R] [CommRing Q]

private theorem pullback_ext {σ : R →+* Q} {q : B →+* Q} {x y : σ.pullback q}
    (h₁ : σ.pullbackFst q x = σ.pullbackFst q y)
    (h₂ : σ.pullbackSnd q x = σ.pullbackSnd q y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

private def pairMap (σ : R →+* Q) (q : B →+* Q)
    (f : A →+* R) (g : A →+* B) (h : σ.comp f = q.comp g) : A →+* σ.pullback q where
  toFun x := ⟨(f x, g x), DFunLike.congr_fun h x⟩
  map_zero' := pullback_ext (map_zero f) (map_zero g)
  map_one' := pullback_ext (map_one f) (map_one g)
  map_add' x y := pullback_ext (map_add f x y) (map_add g x y)
  map_mul' x y := pullback_ext (map_mul f x y) (map_mul g x y)

private theorem fst_mem_ker {σ : R →+* Q} {q : B →+* Q} {x : σ.pullback q}
    (hx : x ∈ RingHom.ker (σ.pullbackSnd q)) : σ.pullbackFst q x ∈ RingHom.ker σ :=
  (show σ x.val.1 = q x.val.2 from x.property).trans (by rw [show x.val.2 = 0 from hx, map_zero])

private def liftDpow (σ : R →+* Q) (q : B →+* Q)
    (η : DividedPowers (RingHom.ker σ)) (m : ℕ) (x : σ.pullback q) : σ.pullback q := by
  classical
  exact if hx : x ∈ RingHom.ker (σ.pullbackSnd q) then
    ⟨(η.dpow m x.val.1, (dividedPowersBot B).dpow m x.val.2), by
      have hy : x.val.1 ∈ RingHom.ker σ := fst_mem_ker hx
      have hz : x.val.2 ∈ (⊥ : Ideal B) := Ideal.mem_bot.mpr hx
      change σ (η.dpow m x.val.1) = q ((dividedPowersBot B).dpow m x.val.2)
      by_cases hm : m = 0
      · simp [hm, η.dpow_zero hy, (dividedPowersBot B).dpow_zero hz]
      · have hy' := η.dpow_mem hm hy
        have hz' := (dividedPowersBot B).dpow_mem hm hz
        rw [RingHom.mem_ker.mp hy', Ideal.mem_bot.mp hz', map_zero]⟩
    else 0

private theorem liftDpow_fst {σ : R →+* Q} {q : B →+* Q}
    {η : DividedPowers (RingHom.ker σ)} {m : ℕ} {x : σ.pullback q}
    (hx : x ∈ RingHom.ker (σ.pullbackSnd q)) :
    σ.pullbackFst q (liftDpow σ q η m x) = η.dpow m (σ.pullbackFst q x) := by
  classical
  simp only [liftDpow, dif_pos hx]
  rfl

private theorem liftDpow_snd {σ : R →+* Q} {q : B →+* Q}
    {η : DividedPowers (RingHom.ker σ)} {m : ℕ} {x : σ.pullback q}
    (hx : x ∈ RingHom.ker (σ.pullbackSnd q)) :
    σ.pullbackSnd q (liftDpow σ q η m x) =
      (dividedPowersBot B).dpow m (σ.pullbackSnd q x) := by
  classical
  simp only [liftDpow, dif_pos hx]
  rfl

private def pullbackDP (σ : R →+* Q) (q : B →+* Q)
    (η : DividedPowers (RingHom.ker σ)) :
    DividedPowers (RingHom.ker (σ.pullbackSnd q)) where
  dpow := liftDpow σ q η
  dpow_null hx := by classical simp [liftDpow, hx]
  dpow_zero hx := by
    apply pullback_ext
    · rw [liftDpow_fst hx, η.dpow_zero (fst_mem_ker hx), map_one]
    · rw [liftDpow_snd hx, (dividedPowersBot B).dpow_zero (Ideal.mem_bot.mpr hx), map_one]
  dpow_one hx := by
    apply pullback_ext
    · rw [liftDpow_fst hx, η.dpow_one (fst_mem_ker hx)]
    · rw [liftDpow_snd hx, (dividedPowersBot B).dpow_one (Ideal.mem_bot.mpr hx)]
  dpow_mem hm hx := by
    rw [RingHom.mem_ker, liftDpow_snd hx]
    exact Ideal.mem_bot.mp ((dividedPowersBot B).dpow_mem hm (Ideal.mem_bot.mpr hx))
  dpow_add hx hy := by
    apply pullback_ext
    · simp only [liftDpow_fst (Ideal.add_mem _ hx hy), map_add, map_sum, map_mul,
        liftDpow_fst hx, liftDpow_fst hy, η.dpow_add (fst_mem_ker hx) (fst_mem_ker hy)]
    · simp only [liftDpow_snd (Ideal.add_mem _ hx hy), map_add, map_sum, map_mul,
        liftDpow_snd hx, liftDpow_snd hy,
        (dividedPowersBot B).dpow_add (Ideal.mem_bot.mpr hx) (Ideal.mem_bot.mpr hy)]
  dpow_mul {n a x} hx := by
    apply pullback_ext
    · simp only [liftDpow_fst (Ideal.mul_mem_left _ a hx), map_mul, map_pow, liftDpow_fst hx,
        η.dpow_mul (fst_mem_ker hx)]
    · simp only [liftDpow_snd (Ideal.mul_mem_left _ a hx), map_mul, map_pow, liftDpow_snd hx,
        (dividedPowersBot B).dpow_mul (Ideal.mem_bot.mpr hx)]
  mul_dpow hx := by
    apply pullback_ext
    · simp only [map_mul, map_natCast, liftDpow_fst hx, η.mul_dpow (fst_mem_ker hx)]
    · simp only [map_mul, map_natCast, liftDpow_snd hx,
        (dividedPowersBot B).mul_dpow (Ideal.mem_bot.mpr hx)]
  dpow_comp {m n x} hm hx := by
    have hz : liftDpow σ q η n x ∈ RingHom.ker (σ.pullbackSnd q) := by
      rw [RingHom.mem_ker, liftDpow_snd hx]
      exact Ideal.mem_bot.mp ((dividedPowersBot B).dpow_mem hm (Ideal.mem_bot.mpr hx))
    apply pullback_ext
    · simp only [liftDpow_fst hz, liftDpow_fst hx, map_mul, map_natCast,
        η.dpow_comp hm (fst_mem_ker hx)]
    · simp only [liftDpow_snd hz, liftDpow_snd hx, map_mul, map_natCast,
        (dividedPowersBot B).dpow_comp hm (Ideal.mem_bot.mpr hx)]

private theorem pullbackDP_fst (σ : R →+* Q) (q : B →+* Q)
    (η : DividedPowers (RingHom.ker σ)) :
    (pullbackDP σ q η).IsDPMorphism η (σ.pullbackFst q) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun _ hx => fst_mem_ker hx), ?_⟩
  intro m x hx
  exact (liftDpow_fst (η := η) (m := m) hx).symm

private theorem pow_dvd_pow_of_le {S : Type*} [CommRing S] (a : S) {i j : ℕ}
    (h : i ≤ j) : a ^ i ∣ a ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨a ^ k, pow_add _ _ _⟩

private theorem pullback_dvd (σ : R →+* Q) (q : B →+* Q)
    (hs : Function.Surjective σ) (c : σ.pullback q) (n : ℕ)
    (hc : (σ.pullbackFst q c) ^ n = 0) {k : ℕ} (hk : n ≤ k) (x : σ.pullback q) :
    c ^ k ∣ x ↔ σ.pullbackFst q x = 0 ∧ (σ.pullbackSnd q c) ^ k ∣ σ.pullbackSnd q x := by
  have hkzero : (σ.pullbackFst q c) ^ k = 0 := by
    obtain ⟨w, hw⟩ := pow_dvd_pow_of_le (σ.pullbackFst q c) hk
    rw [hw, hc, zero_mul]
  constructor
  · rintro ⟨y, rfl⟩
    simp only [map_mul, map_pow, hkzero, zero_mul, true_and]
    exact dvd_mul_right _ _
  · rintro ⟨hx, y, hy⟩
    obtain ⟨z, hz⟩ := hs (q y)
    refine ⟨⟨(z, y), hz⟩, pullback_ext ?_ ?_⟩
    · rw [hx, map_mul, map_pow, hkzero, zero_mul]
    · exact hy.trans (by simp only [map_mul, map_pow]; rfl)

private theorem pullback_complete {b : B} {n : ℕ} (σ : R →+* B ⧸ principalPower b n)
    (hs : Function.Surjective σ) (hb : CompleteAt b)
    (c : σ.pullback (Ideal.Quotient.mk (principalPower b n)))
    (h₁ : (σ.pullbackFst _ c) ^ n = 0) (h₂ : σ.pullbackSnd _ c = b) : CompleteAt c := by
  let q := Ideal.Quotient.mk (principalPower b n)
  let f := σ.pullbackFst q
  let g := σ.pullbackSnd q
  have hk (k : ℕ) (hle : n ≤ k) (x : σ.pullback q) :
      c ^ k ∣ x ↔ f x = 0 ∧ b ^ k ∣ g x := by
    have hgc : g c = b := h₂
    have hdiv := pullback_dvd σ q hs c n h₁ hle x
    change c ^ k ∣ x ↔ f x = 0 ∧ (g c) ^ k ∣ g x at hdiv
    simpa only [hgc] using hdiv
  refine ⟨?_, ?_⟩
  · intro x hx
    apply pullback_ext (σ := σ) (q := q)
    · simpa only [map_zero] using ((hk n le_rfl x).mp (hx n)).1
    · rw [map_zero]
      exact hb.1 (g x) fun k => by
        have h := ((hk (max n k) (le_max_left _ _) x).mp (hx (max n k))).2
        exact (pow_dvd_pow_of_le b (le_max_right n k)).trans h
  · intro x hx
    have hgb : ∀ i j, i ≤ j → b ^ i ∣ g (x i) - g (x j) := by
      intro i j hij
      have hgc : g c = b := h₂
      simpa only [map_sub, map_pow, hgc] using map_dvd g (hx i j hij)
    obtain ⟨z, hz⟩ := hb.2 (g ∘ x) hgb
    have hq : q (g (x n)) = q z := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr (hz n)
    -- The first coordinate stabilizes at level n, and the second converges in B.
    let y : σ.pullback q := ⟨(f (x n), z), (x n).property.trans hq⟩
    have hlate (i : ℕ) (hi : n ≤ i) : c ^ i ∣ x i - y := by
      refine (hk i hi _).mpr ⟨?_, ?_⟩
      · have hf := ((hk n le_rfl _).mp (hx n i hi)).1
        change f (x n - x i) = 0 at hf
        rw [map_sub, sub_eq_zero] at hf
        change f (x i - y) = 0
        rw [map_sub, sub_eq_zero]
        exact hf.symm
      · rw [map_sub]
        exact hz i
    refine ⟨y, fun i => ?_⟩
    have hadd := dvd_add (hx i (max i n) (le_max_left _ _))
      ((pow_dvd_pow_of_le c (le_max_left i n)).trans
        (hlate (max i n) (le_max_right _ _)))
    simpa only [sub_add_sub_cancel] using hadd

private theorem pullback_compatible (π : Λ) (δ : DividedPowers (Ideal.span {π}))
    (b : Λ →+* B) (r : Λ →+* R) (σ : R →+* Q) (q : B →+* Q)
    (h : σ.comp r = q.comp b) (η : DividedPowers (RingHom.ker σ))
    (hb : Function.Injective (fun x : B => b π * x))
    (hη : Compatible π δ r σ η) :
    Compatible π δ (pairMap σ q r b h) (σ.pullbackSnd q) (pullbackDP σ q η) := by
  intro m x hx
  let u := pairMap σ q r b h
  let f := σ.pullbackFst q
  let g := σ.pullbackSnd q
  change g (x * u π) = 0 at hx
  have hx0 : g x = 0 := hb (by
    change b π * g x = b π * 0
    rw [mul_zero, mul_comm, ← show g (u π) = b π from rfl, ← map_mul]
    exact hx)
  have hmemb : x * u π ∈ RingHom.ker g := hx
  change liftDpow σ q η m (x * u π) = x ^ m * u (δ.dpow m π)
  apply pullback_ext (σ := σ) (q := q)
  · rw [liftDpow_fst hmemb, map_mul, map_mul, map_pow]
    exact hη m (f x) (fst_mem_ker hmemb)
  · rw [liftDpow_snd hmemb, hx, map_mul, map_pow]
    change (dividedPowersBot B).dpow m 0 = g x ^ m * b (δ.dpow m π)
    by_cases hm : m = 0
    · simp [hm, δ.dpow_zero (Ideal.mem_span_singleton_self π),
        (dividedPowersBot B).dpow_zero (zero_mem _)]
    · rw [(dividedPowersBot B).dpow_eval_zero hm, hx0, zero_pow hm, zero_mul]

private theorem map_ker_le {S T U V : Type u} [CommRing S] [CommRing T]
    [CommRing U] [CommRing V] {f : S →+* T} {g : U →+* V}
    {h : S →+* U} {j : T →+* V} (hsq : g.comp h = j.comp f) :
    (RingHom.ker f).map h ≤ RingHom.ker g := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change g (h x) = 0
  rw [show g (h x) = j (f x) from DFunLike.congr_fun hsq x,
    RingHom.mem_ker.mp hx, map_zero]

private theorem reduce_comp (θ : A →+* B) (a : A) (b : B) (h : θ a = b) (n : ℕ) :
    (reduceMap θ a b h n).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk (principalPower b n)).comp θ := by
  ext x
  rfl

private theorem mul_pow_injective (b : B) (hb : Function.Injective (fun x : B => b * x))
    (n : ℕ) : Function.Injective (fun x : B => b ^ n * x) := by
  induction n with
  | zero => intro x y h; simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    intro x y h
    apply ih
    apply hb
    simpa only [pow_succ', mul_assoc] using h

private theorem reduced_ker (θ : A →+* B) (hs : Function.Surjective θ)
    (a : A) (b : B) (h : θ a = b) (n : ℕ) :
    RingHom.ker (reduceMap θ a b h n) =
      (RingHom.ker θ).map (Ideal.Quotient.mk (principalPower a n)) := by
  let qA := Ideal.Quotient.mk (principalPower a n)
  let qB := Ideal.Quotient.mk (principalPower b n)
  let θn := reduceMap θ a b h n
  have hsq := reduce_comp θ a b h n
  apply le_antisymm ?_ (map_ker_le hsq)
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hz : qB (θ y) = 0 := (DFunLike.congr_fun hsq y).symm.trans hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨w, hw⟩ := hs z
  have hmem : y - a ^ n * w ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_pow, h, hw, hz, sub_self]
  have hzA : qA (a ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have heq : qA (y - a ^ n * w) = qA y := by
    rw [map_sub, map_mul, hzA, zero_mul, sub_zero]
  exact heq ▸ Ideal.mem_map_of_mem qA hmem

private theorem reduction_stable (θ : A →+* B) (a : A) (b : B) (h : θ a = b)
    (hb : Function.Injective (fun x : B => b * x)) (n : ℕ)
    (γ : DividedPowers (RingHom.ker θ)) :
    γ.IsSubDPIdeal (RingHom.ker (Ideal.Quotient.mk (principalPower a n)) ⊓ RingHom.ker θ) := by
  refine ⟨inf_le_right, ?_⟩
  intro m hm x hx
  rcases hx with ⟨hxq, hxθ⟩
  have hxq' : x ∈ principalPower a n := by
    change x ∈ RingHom.ker (Ideal.Quotient.mk (principalPower a n)) at hxq
    simpa only [Ideal.mk_ker] using hxq
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hxq'
  have hw : w ∈ RingHom.ker θ := by
    change θ (a ^ n * w) = 0 at hxθ
    apply mul_pow_injective b hb n
    simpa only [map_mul, map_pow, h, mul_zero] using hxθ
  refine ⟨?_, γ.dpow_mem hm hxθ⟩
  change γ.dpow m (a ^ n * w) ∈ RingHom.ker (Ideal.Quotient.mk (principalPower a n))
  rw [Ideal.mk_ker, γ.dpow_mul hw]
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ']
  exact ⟨_ , mul_assoc _ _ _⟩

private theorem reduced_compatible (π : Λ) (δ : DividedPowers (Ideal.span {π}))
    (a : Λ →+* A) (b : Λ →+* B) (θ : A →+* B) (h : θ.comp a = b)
    (hs : Function.Surjective θ) (hb : Function.Injective (fun x : B => b π * x))
    (n : ℕ) (hn : 0 < n) (γ : DividedPowers (RingHom.ker θ))
    (hγ : Compatible π δ a θ γ)
    (γn : DividedPowers (RingHom.ker (reduceMap θ (a π) (b π) (DFunLike.congr_fun h π) n)))
    (hqn : γ.IsDPMorphism γn (Ideal.Quotient.mk (principalPower (a π) n))) :
    Compatible π δ ((Ideal.Quotient.mk (principalPower (a π) n)).comp a)
      (reduceMap θ (a π) (b π) (DFunLike.congr_fun h π) n) γn := by
  let qA := Ideal.Quotient.mk (principalPower (a π) n)
  let qB := Ideal.Quotient.mk (principalPower (b π) n)
  have hp : θ (a π) = b π := DFunLike.congr_fun h π
  intro m x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (reduceMap θ (a π) (b π) hp n) (qA y * qA (a π)) = 0 at hx
  rw [← map_mul] at hx
  have hy : qB (θ (y * a π)) = 0 :=
    (DFunLike.congr_fun (reduce_comp θ (a π) (b π) hp n) (y * a π)).symm.trans hx
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  obtain ⟨z, hz⟩ := hs w
  have he : θ y = (b π) ^ (n - 1) * w := by
    apply hb
    simpa only [map_mul, hp, mul_comm (θ y), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hn] using hw
  -- Correct the lift so that its product with the generator lies in the original kernel.
  let y₀ := y - (a π) ^ (n - 1) * z
  have hy₀ : θ y₀ = 0 := by simp only [y₀, map_sub, map_mul, map_pow, hp, hz, he, sub_self]
  have hprod : y₀ * a π ∈ RingHom.ker θ := by simp [RingHom.mem_ker, hy₀]
  have hvanish : qA ((a π) ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hsame (t : A) : qA (y₀ * (a π * t)) = qA (y * (a π * t)) := by
    have ht : y₀ * (a π * t) = y * (a π * t) - (a π) ^ n * (z * t) := by
      have hn' : (a π) ^ n = (a π) ^ (n - 1) * a π :=
        (congrArg (fun j : ℕ => (a π) ^ j) (Nat.sub_add_cancel hn)).symm.trans (pow_succ _ _)
      dsimp only [y₀]
      rw [hn']
      ring
    simp only [ht, map_sub, map_mul, hvanish, zero_mul, sub_zero]
  have hdiv (t : A) : qA y₀ * qA (a π * t) = qA y * qA (a π * t) := by
    simpa only [map_mul] using hsame t
  change γn.dpow m (qA y * qA (a π)) = qA y ^ m * qA (a (δ.dpow m π))
  have hmuleq : qA y₀ * qA (a π) = qA y * qA (a π) := by simpa using hdiv (1 : A)
  rw [← hmuleq]
  rw [← map_mul, hqn.dpow_comp _ hprod, hγ m y₀ hprod, map_mul, map_pow]
  by_cases hm : m = 0
  · simp only [hm, pow_zero, one_mul]
    rfl
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
      (δ.dpow_mem hm (Ideal.mem_span_singleton_self π))
    rw [hd, map_mul a]
    have hpows : ∀ k : ℕ, qA y₀ ^ k * qA (a π * a d) = qA y ^ k * qA (a π * a d) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          _ = qA y₀ ^ k * (qA y₀ * qA (a π * a d)) := by rw [pow_succ, mul_assoc]
          _ = qA y * (qA y₀ ^ k * qA (a π * a d)) := by rw [hdiv]; ring
          _ = _ := by rw [ih, pow_succ]; ring
    simpa only [map_mul] using hpows m

private theorem descend_dpmorphism {S T U V : Type u} [CommRing S] [CommRing T]
    [CommRing U] [CommRing V] {I : Ideal S}
    {q : S →+* S ⧸ I} (hq : Function.Surjective q)
    {θ : S →+* T} {θn : S ⧸ I →+* V} {σ : U →+* V}
    {γ : DividedPowers (RingHom.ker θ)} {γn : DividedPowers (RingHom.ker θn)}
    {η : DividedPowers (RingHom.ker σ)} (hγ : γ.IsDPMorphism γn q)
    (hmap : RingHom.ker θn = (RingHom.ker θ).map q)
    {F : S ⧸ I →+* U} (hF : σ.comp F = θn)
    (h : γ.IsDPMorphism η (F.comp q)) : γn.IsDPMorphism η F := by
  refine ⟨?_, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change σ (F x) = 0
    exact (DFunLike.congr_fun hF x).trans hx
  · intro m x hx
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp (hmap ▸ hx)
    have he := h.dpow_comp (n := m) z hz
    change η.dpow m (F (q z)) = F (q (γ.dpow m z)) at he
    rw [hγ.dpow_comp _ hz, he]

end

end OMA.S_mo_269329

open OMA.S_mo_269329 in
theorem OMA.solution : type_of% @OMA.S_mo_269329.main := by
  intro Λ B A _ _ _ π δ b a θ γ hbase hs hreg hB _ hγ huniv n hn
  dsimp only
  let qA := Ideal.Quotient.mk (principalPower (a π) n)
  let qB := Ideal.Quotient.mk (principalPower (b π) n)
  have hp : θ (a π) = b π := DFunLike.congr_fun hbase π
  let θn := reduceMap θ (a π) (b π) hp n
  have hsq : θn.comp qA = qB.comp θ := reduce_comp θ _ _ hp n
  have hsred : Function.Surjective θn := by
    intro v
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨z, rfl⟩ := hs w
    exact ⟨qA z, DFunLike.congr_fun hsq z⟩
  have hker : RingHom.ker θn = (RingHom.ker θ).map qA := reduced_ker θ hs _ _ hp n
  have hstable := reduction_stable θ (a π) (b π) hp hreg n γ
  let γn := DividedPowers.Quotient.OfSurjective.dividedPowers γ
    Ideal.Quotient.mk_surjective hker hstable
  have hqDP : γ.IsDPMorphism γn qA :=
    DividedPowers.Quotient.OfSurjective.isDPMorphism γ
      Ideal.Quotient.mk_surjective hker hstable
  have hcomp := reduced_compatible π δ a b θ hbase hs hreg n hn γ hγ γn hqDP
  refine ⟨θn, γn, hsq, hsred, hqDP, hcomp, ?_⟩
  intro R _ r σ η hr0 hr hσ hη
  let U := σ.pullback qB
  let e := σ.pullbackFst qB
  let g := σ.pullbackSnd qB
  let u := pairMap σ qB r b hr
  let ξ := pullbackDP σ qB η
  have he : Function.Surjective e :=
    RingHom.surjective_pullbackFst_of_surjective σ qB Ideal.Quotient.mk_surjective
  have hg : Function.Surjective g := RingHom.surjective_pullbackSnd_of_surjective σ qB hσ
  have hesq : σ.comp e = qB.comp g := RingHom.pullback_comm_sq ..
  have heg : e.comp u = r := rfl
  have hgg : g.comp u = b := rfl
  have hξ : Compatible π δ u g ξ := pullback_compatible π δ b r σ qB hr η hreg hη
  have hξe : ξ.IsDPMorphism η e := pullbackDP_fst σ qB η
  have hU : CompleteAt (u π) := pullback_complete σ hσ hB (u π) hr0 rfl
  have heker : RingHom.ker e = principalPower (u π) n := by
    ext x
    rw [Ideal.mem_span_singleton, pullback_dvd σ qB hσ (u π) n hr0 le_rfl]
    change e x = 0 ↔ e x = 0 ∧ (b π) ^ n ∣ g x
    refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (DFunLike.congr_fun hesq x).symm.trans (by simp [hx])
  constructor
  · refine ⟨U, inferInstance, u, g, e, ξ, hgg, heg, hesq, hg, he, heker, hU, hξ, hξe, ?_⟩
    intro y
    have hy : σ y = 0 := y.property
    let x : U := ⟨((y : R), 0), by
      change σ y = qB 0
      rwa [map_zero]⟩
    refine ⟨⟨x, show g x = 0 from rfl⟩, rfl, ?_⟩
    intro z hz
    apply Subtype.ext
    exact pullback_ext (σ := σ) (q := qB) hz z.property
  · obtain ⟨F, ⟨hFa, hFg, hFDP⟩, huniq⟩ := huniv U u g ξ hgg hg hU hξ
    have hm : ∀ x ∈ principalPower (a π) n, (e.comp F) x = 0 := by
      intro x hx
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hx
      have hfπ : (e.comp F) (a π) = r π :=
        (DFunLike.congr_fun hFa π).trans rfl |> congrArg e
      rw [map_mul, map_pow, hfπ, hr0, zero_mul]
    let Fbar := Ideal.Quotient.lift (principalPower (a π) n) (e.comp F) hm
    have hFbar : Fbar.comp qA = e.comp F := rfl
    have hFr : Fbar.comp (qA.comp a) = r := by
      rw [← RingHom.comp_assoc, hFbar, RingHom.comp_assoc, hFa, heg]
    have hFσ : σ.comp Fbar = θn := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      change σ (e (F x)) = θn (qA x)
      rw [show σ (e (F x)) = qB (g (F x)) from DFunLike.congr_fun hesq (F x),
        show g (F x) = θ x from DFunLike.congr_fun hFg x]
      exact (DFunLike.congr_fun hsq x).symm
    have hFDP' : γ.IsDPMorphism η (Fbar.comp qA) := by
      rw [hFbar]
      exact hξe.comp η hFDP
    have hFbarDP : γn.IsDPMorphism η Fbar :=
      descend_dpmorphism Ideal.Quotient.mk_surjective hqDP hker hFσ hFDP'
    refine ⟨Fbar, ⟨hFr, hFσ, hFbarDP⟩, ?_⟩
    intro H hH
    rcases hH with ⟨hHa, hHσ, hHDP⟩
    have hc : σ.comp (H.comp qA) = qB.comp θ := by
      rw [← RingHom.comp_assoc, hHσ, hsq]
    -- Lift any competing map to the same pullback and apply initiality there.
    let L := pairMap σ qB (H.comp qA) θ hc
    have hLa : L.comp a = u := by
      apply RingHom.ext
      intro x
      exact pullback_ext (σ := σ) (q := qB)
        (DFunLike.congr_fun hHa x) (DFunLike.congr_fun hbase x)
    have hLg : g.comp L = θ := rfl
    have hLDP : γ.IsDPMorphism ξ L := by
      refine ⟨map_ker_le (j := RingHom.id B) hLg, ?_⟩
      intro m x hx
      have hx' : L x ∈ RingHom.ker g := hx
      have hd : (H.comp qA) (γ.dpow m x) = η.dpow m ((H.comp qA) x) :=
        ((hHDP.comp η hqDP).dpow_comp x hx).symm
      change liftDpow σ qB η m (L x) = L (γ.dpow m x)
      apply pullback_ext (σ := σ) (q := qB)
      · exact (liftDpow_fst hx').trans hd.symm
      · rw [liftDpow_snd hx']
        change (dividedPowersBot B).dpow m (θ x) = θ (γ.dpow m x)
        by_cases hm : m = 0
        · rw [hm, (dividedPowersBot B).dpow_zero (Ideal.mem_bot.mpr hx), γ.dpow_zero hx,
            map_one]
        · rw [RingHom.mem_ker.mp hx, (dividedPowersBot B).dpow_eval_zero hm,
            RingHom.mem_ker.mp (γ.dpow_mem hm hx)]
    have hu : L = F := huniq L ⟨hLa, hLg, hLDP⟩
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun (congrArg (fun k => e.comp k) hu) x

