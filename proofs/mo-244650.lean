import OMAStatements.S_mo_244650
import Mathlib

open OMA.S_mo_244650

private lemma isStandard_equiv {PicS PicX : Type} [AddCommGroup PicS] [AddCommGroup PicX]
    (piStar : PicS →+ PicX) (K : PicX) (h : isStandard piStar K) :
    Nonempty (PicX ≃+ PicS × ℤ) := by
  let fwd : (PicS × ℤ) →+ PicX :=
    { toFun := fun p => piStar p.1 + p.2 • K
      map_zero' := by simp
      map_add' := fun a b => by
        change piStar (a.1 + b.1) + (a.2 + b.2) • K = (piStar a.1 + a.2 • K) + (piStar b.1 + b.2 • K)
        rw [map_add, add_zsmul]; abel }
  have hbij : Function.Bijective fwd := by
    constructor
    · intro a b hab
      obtain ⟨p, _, huniq⟩ := h (fwd a)
      exact (huniq a rfl).trans (huniq b hab.symm).symm
    · intro L
      obtain ⟨p, hp, _⟩ := h L
      exact ⟨p, hp⟩
  exact ⟨(AddEquiv.ofBijective fwd hbij).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_244650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro PicS PicX _ _ piStar K hstd
    refine ⟨fun a b hab => ?_, isStandard_equiv piStar K hstd⟩
    obtain ⟨p, _, huniq⟩ := hstd (piStar a)
    have ha : (a, (0 : ℤ)) = p := huniq (a, 0) (by simp)
    have hb : (b, (0 : ℤ)) = p := huniq (b, 0) (by simp [hab])
    exact congrArg Prod.fst (ha.trans hb.symm)
  · intro PicS PicX _ _ piStar K c hstd _
    have hstd1 : isStandard (liftMap piStar) (K, ((c - 1 : ℕ) : ℤ)) := by
      intro ⟨L, a⟩
      obtain ⟨⟨M, k⟩, hMk, huniq⟩ := hstd L
      refine ⟨((M, a - k * ((c - 1 : ℕ) : ℤ)), k), ?_, ?_⟩
      · apply Prod.ext
        · change piStar M + k • K = L; exact hMk
        · change a - k * ((c - 1 : ℕ) : ℤ) + k • ((c - 1 : ℕ) : ℤ) = a
          change a - k * ((c - 1 : ℕ) : ℤ) + k * ((c - 1 : ℕ) : ℤ) = a; ring
      · rintro ⟨⟨M', b'⟩, k'⟩ hEq
        have h1 : piStar M' + k' • K = L := congrArg Prod.fst hEq
        have h2 : b' + k' • ((c - 1 : ℕ) : ℤ) = a := congrArg Prod.snd hEq
        have hpair : (M', k') = (M, k) := huniq (M', k') h1
        have hM : M' = M := congrArg Prod.fst hpair
        have hk : k' = k := congrArg Prod.snd hpair
        subst hM; subst hk
        change b' + k' * ((c - 1 : ℕ) : ℤ) = a at h2
        have hb : b' = a - k' * ((c - 1 : ℕ) : ℤ) := by linarith
        exact Prod.ext (Prod.ext rfl hb) rfl
    exact ⟨hstd1, isStandard_equiv (liftMap piStar) (K, ((c - 1 : ℕ) : ℤ)) hstd1⟩
  · intro r f K hstd
    obtain ⟨e⟩ := isStandard_equiv f K hstd
    -- Even easier: tensor with ℚ / reduce mod 2 via explicit finset of 2^(r+3) pairwise non-diff-even vectors!
    let A := (Fin (r + 3) → ZMod 2)
    let B := (Fin (r + 1) → ZMod 2) × ZMod 2
    let liftA : A → (Fin (r + 3) → ℤ) := fun a i => (a i).val
    let projB : ((Fin (r + 1) → ℤ) × ℤ) → B := fun p => (fun i => (p.1 i : ZMod 2), (p.2 : ZMod 2))
    have hinj : Function.Injective (fun a : A => projB (e (liftA a))) := by
      intro a b hab
      have h1 : ∀ i : Fin (r + 1), ((e (liftA a)).1 i : ZMod 2) = ((e (liftA b)).1 i : ZMod 2) :=
        fun i => congrFun (congrArg Prod.fst hab) i
      have h2 : ((e (liftA a)).2 : ZMod 2) = ((e (liftA b)).2 : ZMod 2) := congrArg Prod.snd hab
      have heven : ∃ q : (Fin (r + 1) → ℤ) × ℤ, e (liftA a) - e (liftA b) = (2 : ℤ) • q := by
        refine ⟨(fun i => ((e (liftA a)).1 i - (e (liftA b)).1 i) / 2,
          ((e (liftA a)).2 - (e (liftA b)).2) / 2), ?_⟩
        apply Prod.ext
        · funext i
          have hd : (2 : ℤ) ∣ (e (liftA a)).1 i - (e (liftA b)).1 i := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; exact sub_eq_zero.mpr (h1 i)
          change (e (liftA a)).1 i - (e (liftA b)).1 i = 2 * (((e (liftA a)).1 i - (e (liftA b)).1 i) / 2)
          obtain ⟨k, hk⟩ := hd; omega
        · have hd : (2 : ℤ) ∣ (e (liftA a)).2 - (e (liftA b)).2 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; exact sub_eq_zero.mpr h2
          change (e (liftA a)).2 - (e (liftA b)).2 = 2 * (((e (liftA a)).2 - (e (liftA b)).2) / 2)
          obtain ⟨k, hk⟩ := hd; omega
      obtain ⟨q, hq⟩ := heven
      have hsub : liftA a - liftA b = (2 : ℤ) • e.symm q := by
        have := congrArg e.symm hq
        rwa [map_sub, map_zsmul, e.symm_apply_apply, e.symm_apply_apply] at this
      funext i
      have hi : ((liftA a - liftA b) i : ZMod 2) = 0 := by
        rw [hsub]
        change (((2 : ℤ) * e.symm q i : ℤ) : ZMod 2) = 0
        rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
      have ha : ((liftA a i : ℤ) : ZMod 2) = a i := by
        change (((a i).val : ℤ) : ZMod 2) = a i; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hb : ((liftA b i : ℤ) : ZMod 2) = b i := by
        change (((b i).val : ℤ) : ZMod 2) = b i; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hsub_ev : ((liftA a i - liftA b i : ℤ) : ZMod 2) = 0 := hi
      rw [Int.cast_sub, ha, hb] at hsub_ev
      exact sub_eq_zero.mp hsub_ev
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [A, B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
    have hpow : 2 ^ (r + 1) * 2 = 2 ^ (r + 2) := (pow_succ 2 (r + 1)).symm
    rw [hpow] at hcard
    have hlt : 2 ^ (r + 2) < 2 ^ (r + 3) := by
      rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
      have : 0 < 2 ^ (r + 2) := pow_pos (by norm_num) _
      omega
    omega
  · intro PicS _ D m
    refine ⟨rfl, rfl, rfl, rfl, by simp [strictDisc], ?_, ?_⟩
    · simp only [redDisc]
      omega
    · simp only [redDisc]
      omega
  · intro sDE m hs; linarith
