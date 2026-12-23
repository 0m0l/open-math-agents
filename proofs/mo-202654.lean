import OMAStatements.S_mo_202654
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.Mo202654Helpers

open OMA.S_mo_202654

private abbrev toCommRing {K : Type} (R : CommRingData K) : CommRing K :=
  let add_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  let mul_zero : ∀ a, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h' := congrArg (fun x => R.add x (R.neg (R.mul a R.zero))) h
    change R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) =
      R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) at h'
    rw [R.add_neg, R.add_assoc, R.add_neg, add_zero] at h'
    exact h'.symm
  let ns : Nat → K → K := fun n a => Nat.rec R.zero (fun _ x => R.add x a) n
  let zs : Int → K → K
    | .ofNat n, a => ns n a
    | .negSucc n, a => R.neg (ns (n + 1) a)
  { add := R.add
    add_assoc := R.add_assoc
    zero := R.zero
    zero_add := R.zero_add
    add_zero := add_zero
    neg := R.neg
    neg_add_cancel := fun a => (R.add_comm _ _).trans (R.add_neg a)
    nsmul := ns
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zs
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    add_comm := R.add_comm
    mul := R.mul
    mul_assoc := R.mul_assoc
    one := R.one
    one_mul := R.one_mul
    mul_one := fun a => (R.mul_comm _ _).trans (R.one_mul a)
    zero_mul := fun a => (R.mul_comm _ _).trans (mul_zero a)
    mul_zero := mul_zero
    left_distrib := R.left_distrib
    right_distrib := fun a b c =>
      (R.mul_comm _ _).trans ((R.left_distrib c a b).trans
        (congrArg₂ R.add (R.mul_comm c a) (R.mul_comm c b)))
    mul_comm := R.mul_comm }

private lemma mod_add_zero {K H : Type} {R : CommRingData K} (M : ModData R H) (x : H) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma mod_eq_zero_of_add_self {K H : Type} {R : CommRingData K} (M : ModData R H)
    {x : H} (h : M.add x x = x) : x = M.zero := by
  have h' : M.add (M.add x x) (M.neg x) = M.add x (M.neg x) :=
    congrArg (fun y => M.add y (M.neg x)) h
  rw [M.add_assoc, M.add_neg, mod_add_zero] at h'
  exact h'

private lemma mod_smul_zero {K H : Type} {R : CommRingData K} (M : ModData R H) (c : K) :
    M.smul c M.zero = M.zero := by
  apply mod_eq_zero_of_add_self M
  rw [← M.smul_add, M.zero_add]

private lemma mod_zero_smul {K H : Type} {R : CommRingData K} (M : ModData R H) (x : H) :
    M.smul R.zero x = M.zero := by
  apply mod_eq_zero_of_add_self M
  rw [← M.add_smul, R.zero_add]

private lemma act_zero_vec {K A H : Type} {R : CommRingData K}
    {Alg : CommAlgData R A} {M : ModData R H} (π : AlgRep Alg M) (f : A) :
    π.act f M.zero = M.zero := by
  apply mod_eq_zero_of_add_self M
  rw [← π.act_add_vec, M.zero_add]

private lemma proj_zero {K H : Type} {R : CommRingData K} {M : ModData R H} {m : Nat}
    (P : FinitePVM M m) (i : Fin m) : P.proj i M.zero = M.zero := by
  apply mod_eq_zero_of_add_self M
  rw [← P.proj_add, M.zero_add]

private lemma msum_zero {K H : Type} {R : CommRingData K} (M : ModData R H) :
    ∀ {m : Nat} {f : Fin m → H}, (∀ i, f i = M.zero) → msum M f = M.zero
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [msum, msum_zero M (m := m) (fun i => hf i.castSucc), hf (Fin.last m), M.zero_add]

private lemma map_msum {K H : Type} {R : CommRingData K} (M : ModData R H)
    (φ : H → H) (h0 : φ M.zero = M.zero) (hadd : ∀ x y, φ (M.add x y) = M.add (φ x) (φ y)) :
    ∀ {m : Nat} (f : Fin m → H), φ (msum M f) = msum M (fun i => φ (f i))
  | 0, _ => h0
  | m + 1, f => by
    simp only [msum, hadd, map_msum M φ h0 hadd (m := m) (fun i => f i.castSucc)]

private lemma msum_single {K H : Type} {R : CommRingData K} (M : ModData R H) :
    ∀ {m : Nat} (f : Fin m → H) (i : Fin m), (∀ j, j ≠ i → f j = M.zero) → msum M f = f i
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, f, i, h => by
    refine Fin.lastCases (motive := fun i =>
      (∀ j, j ≠ i → f j = M.zero) → msum M f = f i) ?_ ?_ i h
    · intro hi
      have hz := msum_zero M (m := m) (fun j => hi j.castSucc (Fin.castSucc_ne_last j))
      simp only [msum, hz, M.zero_add]
    · intro k hk
      have hz := hk (Fin.last m) (Fin.castSucc_ne_last k).symm
      rw [msum, hz, mod_add_zero]
      exact msum_single M (fun j : Fin m => f j.castSucc) k (fun j hj =>
        hk j.castSucc (fun heq => hj (Fin.castSucc_inj.mp heq)))

private lemma spectrum_iff {K A H : Type} {R : CommRingData K} {Alg : CommAlgData R A}
    {M : ModData R H} {m : Nat} (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM M m)
    (π : AlgRep Alg M) (hne : R.one ≠ R.zero)
    (htf : ∀ c x, M.smul c x = M.zero → c = R.zero ∨ x = M.zero)
    (hact : ∀ f a, π.act f a = integratedAction F P f a)
    (hbump : ∀ γ, ∃ e, F.ft e γ = R.one ∧ ∀ j, j ≠ γ → F.ft e j = R.zero)
    (a : H) (γ : Fin m) : ArvesonSpec F π a γ ↔ P.proj γ a ≠ M.zero := by
  constructor
  · intro hs hz
    obtain ⟨e, he, hj⟩ := hbump γ
    have ha : AnnIdeal π a e := by
      change π.act e a = M.zero
      rw [hact, integratedAction]
      apply msum_zero
      intro j
      by_cases h : j = γ
      · rw [h, hz, mod_smul_zero]
      · rw [hj j h, mod_zero_smul]
    exact hne (he.symm.trans (hs e ha))
  · intro hn f hf
    change π.act f a = M.zero at hf
    have h := congrArg (P.proj γ) hf
    rw [hact, integratedAction, proj_zero, map_msum M (P.proj γ) (proj_zero P γ) (P.proj_add γ)] at h
    have hs := msum_single M (fun j => P.proj γ (M.smul (F.ft f j) (P.proj j a))) γ (by
      intro j hj
      rw [P.proj_smul, P.proj_orth γ j a hj.symm, mod_smul_zero])
    rw [hs, P.proj_smul, P.proj_idem] at h
    exact (htf _ _ h).resolve_right hn

private lemma subset_iff {K A H : Type} {R : CommRingData K} {Alg : CommAlgData R A}
    {M : ModData R H} {m : Nat} (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM M m)
    (π : AlgRep Alg M) (hs : ∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ M.zero)
    (E : Fin m → Bool) (a : H) :
    ArvesonSubspace F π (fun γ => E γ = true) a ↔ pvmSubset P E a = a := by
  classical
  constructor
  · intro h
    have ht : (fun i => if E i then P.proj i a else M.zero) = fun i => P.proj i a := by
      funext i
      cases hi : E i
      · have hz : P.proj i a = M.zero := by
          by_contra hn
          have ht : E i = true := h i ((hs a i).2 hn)
          simp [hi] at ht
        simp [hz]
      · simp
    rw [pvmSubset, ht, P.sum_proj]
  · intro h i hi
    have hn := (hs a i).1 hi
    cases he : E i
    · exfalso
      have hp := congrArg (P.proj i) h
      rw [pvmSubset, map_msum M (P.proj i) (proj_zero P i) (P.proj_add i)] at hp
      have hz : msum M (fun j => P.proj i (if E j then P.proj j a else M.zero)) = M.zero := by
        apply msum_zero
        intro j
        by_cases hj : j = i
        · simp only [hj, he, Bool.false_eq_true, if_false, proj_zero]
        · cases hjE : E j
          · exact proj_zero P i
          · exact P.proj_orth i j a (Ne.symm hj)
      exact hn (hp.symm.trans hz)
    · rfl

private lemma fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi : i.val < 2 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  exact h.imp Fin.ext Fin.ext

private lemma msum_two {K H : Type} {R : CommRingData K} (M : ModData R H) (f : Fin 2 → H) :
    msum M f = M.add (f 0) (f 1) := by
  change M.add (M.add M.zero (f 0)) (f 1) = _
  rw [M.zero_add]

end OMA.Mo202654Helpers

open OMA.S_mo_202654 OMA.Mo202654Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_202654.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A H Γ R Alg M F π
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨π.act_zero a, ?_, ?_, ?_⟩
      · intro f g hf hg
        change π.act (Alg.mod.add f g) a = M.zero
        rw [π.act_add_alg, hf, hg, M.zero_add]
      · intro c f hf
        change π.act (Alg.mod.smul c f) a = M.zero
        rw [π.act_smul_alg, hf, mod_smul_zero]
      · intro f g hg
        change π.act (Alg.mul f g) a = M.zero
        rw [π.act_mul, hg, act_zero_vec]
    · intro hdom a b γ hsp
      by_contra hn
      have ha : ¬ ArvesonSpec F π a γ := fun h => hn (Or.inl h)
      have hb : ¬ ArvesonSpec F π b γ := fun h => hn (Or.inr h)
      simp only [ArvesonSpec, not_forall] at ha hb
      obtain ⟨f, hf, hnf⟩ := ha
      obtain ⟨g, hg, hng⟩ := hb
      have hfa : π.act (Alg.mul f g) a = M.zero := by
        rw [Alg.mul_comm, π.act_mul, hf, act_zero_vec]
      have hgb : π.act (Alg.mul f g) b = M.zero := by
        rw [π.act_mul, hg, act_zero_vec]
      have hfg : AnnIdeal π (M.add a b) (Alg.mul f g) := by
        change π.act (Alg.mul f g) (M.add a b) = M.zero
        rw [π.act_add_vec, hfa, hgb, M.zero_add]
      have hz := hsp (Alg.mul f g) hfg
      rw [F.ft_mul] at hz
      exact (hdom _ _ hz).elim hnf hng
    · intro h a γ hs f hf
      apply hs f
      change π.act f (π.act h a) = M.zero
      rw [← π.act_mul, Alg.mul_comm, π.act_mul, hf, act_zero_vec]
    · intro U Uinv hInv hComm hInvZero hUZero a γ
      constructor
      · intro hs f hf
        apply hs f
        change π.act f (U a) = M.zero
        rw [hComm, hf, hUZero]
      · intro hs f hf
        apply hs f
        change π.act f (U a) = M.zero at hf
        rw [hComm] at hf
        have h := congrArg Uinv hf
        rw [hInv, hInvZero] at h
        exact h
    · intro E₁ E₂
      refine ⟨fun h a ha γ hγ => h γ (ha γ hγ), ?_⟩
      intro a
      exact ⟨fun h => ⟨fun γ hs => (h γ hs).1, fun γ hs => (h γ hs).2⟩,
        fun ⟨h₁, h₂⟩ γ hs => ⟨h₁ γ hs, h₂ γ hs⟩⟩
  · intro K A H R Alg M m F P π hne htf hact hbump
    have hs := spectrum_iff F P π hne htf hact hbump
    exact ⟨hs, subset_iff F P π hs⟩
  · intro K A H Γ R Alg M F π P E hloc hreg a ha γ hs
    by_contra hn
    obtain ⟨f, hf, hnf⟩ := hreg γ hn
    have hann : AnnIdeal π a f := by
      change π.act f a = M.zero
      exact ha ▸ hloc f a hf
    exact hnf (hs f hann)
  · intro K R half hhalf hne hdom
    letI : CommRing K := toCommRing R
    have hone : (1 : K) ≠ 0 := hne
    have ht : half * (1 + 1) = (1 : K) := hhalf
    have add_eq (x y : K) : R.add x y = x + y := rfl
    have mul_eq (x y : K) : R.mul x y = x * y := rfl
    have hh : half + half = 1 := by
      calc
        half + half = half * (1 + 1) := by ring
        _ = 1 := hhalf
    have hhalf_ne : half ≠ 0 := by
      intro hz
      exact hone (by simpa [hz] using hh.symm)
    have az (i : Fin 2) : (z2Alg R).mod.zero i = 0 := rfl
    have aa (f g : Fin 2 → K) (i : Fin 2) :
        (z2Alg R).mod.add f g i = f i + g i := rfl
    have asc (c : K) (f : Fin 2 → K) (i : Fin 2) :
        (z2Alg R).mod.smul c f i = c * f i := rfl
    have am₀ (f g : Fin 2 → K) :
        (z2Alg R).mul f g 0 = f 0 * g 0 + f 1 * g 1 := rfl
    have am₁ (f g : Fin 2 → K) :
        (z2Alg R).mul f g 1 = f 0 * g 1 + f 1 * g 0 := rfl
    have vz : (vec2Mod R).zero = (0, 0) := rfl
    have va (v w : K × K) : (vec2Mod R).add v w = (v.1 + w.1, v.2 + w.2) := rfl
    have vs (c : K) (v : K × K) : (vec2Mod R).smul c v = (c * v.1, c * v.2) := rfl
    have ft₀ (f : Fin 2 → K) : z2FourierVal R f 0 = f 0 + f 1 := rfl
    have ft₁ (f : Fin 2 → K) : z2FourierVal R f 1 = f 0 + -f 1 := rfl
    have p₀ (v : K × K) :
        z2Proj R half 0 v = (half * (v.1 + v.2), half * (v.1 + v.2)) := rfl
    have p₁ (v : K × K) :
        z2Proj R half 1 v = (half * (v.1 + -v.2), half * (v.2 + -v.1)) := rfl
    have act (f : Fin 2 → K) (v : K × K) :
        z2SwapAct R f v = (f 0 * v.1 + f 1 * v.2, f 0 * v.2 + f 1 * v.1) := rfl
    let F : FourierData (Γ := Fin 2) (z2Alg R) := {
      ft := z2FourierVal R
      ft_zero := fun i => by
        rcases fin_two i with rfl | rfl
        · change _ = (0 : K)
          simp [ft₀, az]
        · change _ = (0 : K)
          simp [ft₁, az]
      ft_add := fun f g i => by
        rcases fin_two i with rfl | rfl <;> simp only [ft₀, ft₁, aa, add_eq] <;> ring
      ft_smul := fun c f i => by
        rcases fin_two i with rfl | rfl <;> simp only [ft₀, ft₁, asc, mul_eq] <;> ring
      ft_mul := fun f g i => by
        rcases fin_two i with rfl | rfl <;> simp only [ft₀, ft₁, am₀, am₁, mul_eq] <;> ring
    }
    let P : FinitePVM (vec2Mod R) 2 := {
      proj := z2Proj R half
      proj_add := fun i v w => by
        rcases fin_two i with rfl | rfl <;>
          simp only [p₀, p₁, va, Prod.mk.injEq] <;> constructor <;> ring
      proj_smul := fun i c v => by
        rcases fin_two i with rfl | rfl <;>
          simp only [p₀, p₁, vs, Prod.mk.injEq] <;> constructor <;> ring
      proj_idem := fun i v => by
        rcases fin_two i with rfl | rfl
        · simp only [p₀, Prod.mk.injEq, and_self]
          linear_combination (half * (v.1 + v.2)) * hh
        · simp only [p₁, Prod.mk.injEq]
          constructor
          · linear_combination (half * (v.1 - v.2)) * hh
          · linear_combination (half * (v.2 - v.1)) * hh
      proj_orth := fun i j v hij => by
        rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl
        · exact (hij rfl).elim
        · simp only [p₀, p₁, vz, Prod.mk.injEq, and_self]
          ring
        · simp [p₀, p₁, vz]
        · exact (hij rfl).elim
      sum_proj := fun v => by
        rw [msum_two, p₀, p₁, va]
        apply Prod.ext
        · change half * (v.1 + v.2) + half * (v.1 + -v.2) = v.1
          linear_combination v.1 * hh
        · change half * (v.1 + v.2) + half * (v.2 + -v.1) = v.2
          linear_combination v.2 * hh
    }
    let π : AlgRep (z2Alg R) (vec2Mod R) := {
      act := z2SwapAct R
      act_zero := fun v => by simp [act, az, vz]
      act_add_alg := fun f g v => by
        simp only [act, aa, va, Prod.mk.injEq]
        constructor <;> ring
      act_smul_alg := fun c f v => by
        simp only [act, asc, vs, Prod.mk.injEq]
        constructor <;> ring
      act_mul := fun f g v => by
        simp only [act, am₀, am₁, Prod.mk.injEq]
        constructor <;> ring
      act_add_vec := fun f v w => by
        simp only [act, va, Prod.mk.injEq]
        constructor <;> ring
      act_smul_vec := fun f c v => by
        simp only [act, vs, Prod.mk.injEq]
        constructor <;> ring
    }
    have hact : ∀ f v, π.act f v = integratedAction F P f v := by
      intro f v
      change z2SwapAct R f v = msum (vec2Mod R)
        (fun i => (vec2Mod R).smul (z2FourierVal R f i) (z2Proj R half i v))
      simp only [msum_two, act, ft₀, ft₁, p₀, p₁, va, vs, Prod.mk.injEq]
      constructor
      · linear_combination -(f 0 * v.1 + f 1 * v.2) * hh
      · linear_combination -(f 0 * v.2 + f 1 * v.1) * hh
    have htf (c : K) (v : K × K) :
        (vec2Mod R).smul c v = (vec2Mod R).zero → c = R.zero ∨ v = (vec2Mod R).zero := by
      intro hv
      have h₀ : R.mul c v.1 = R.zero := congrArg Prod.fst hv
      have h₁ : R.mul c v.2 = R.zero := congrArg Prod.snd hv
      rcases hdom _ _ h₀ with hc | h₀'
      · exact Or.inl hc
      · rcases hdom _ _ h₁ with hc | h₁'
        · exact Or.inl hc
        · exact Or.inr (Prod.ext h₀' h₁')
    have hbump (i : Fin 2) :
        ∃ e, F.ft e i = R.one ∧ ∀ j, j ≠ i → F.ft e j = R.zero := by
      rcases fin_two i with rfl | rfl
      · refine ⟨fun _ => half, hh, ?_⟩
        intro j hj
        rcases fin_two j with rfl | rfl
        · exact (hj rfl).elim
        · change half + -half = 0
          exact add_neg_cancel half
      · let e : Fin 2 → K := fun j => if j.val = 0 then half else -half
        refine ⟨e, ?_, ?_⟩
        · change half + -(-half) = 1
          simpa using hh
        · intro j hj
          rcases fin_two j with rfl | rfl
          · change half + -half = 0
            exact add_neg_cancel half
          · exact (hj rfl).elim
    have hs := spectrum_iff F P π hne htf hact hbump
    refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hact, ?_, ?_, ?_⟩
    · intro i
      rw [hs]
      change (z2Proj R half i (1, 1) ≠ (0, 0)) ↔ i = (0 : Fin 2)
      rcases fin_two i with rfl | rfl
      · simp [p₀, ht, hone]
      · simp [p₁]
    · intro i
      rw [hs]
      change (z2Proj R half i (1, -1) ≠ (0, 0)) ↔ i = (1 : Fin 2)
      rcases fin_two i with rfl | rfl
      · simp [p₀]
      · simp [p₁, ht, hone]
    · intro i
      rw [hs]
      change z2Proj R half i (1, 0) ≠ (0, 0)
      rcases fin_two i with rfl | rfl
      · simp [p₀, hhalf_ne]
      · simp [p₁, hhalf_ne]
