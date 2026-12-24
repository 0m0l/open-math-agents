import OMAStatements.S_mo_202654
import Mathlib

open OMA.S_mo_202654

namespace OMA.P_mo_202654

def ringOf {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

variable {K H A : Type} {R : CommRingData K} (M : ModData R H)

lemma add_cancel_zero (x : H) (h : M.add x x = x) : x = M.zero := by
  have e := congrArg (fun y => M.add y (M.neg x)) h
  change M.add (M.add x x) (M.neg x) = M.add x (M.neg x) at e
  simpa only [M.add_assoc, M.add_neg, M.add_comm x M.zero, M.zero_add] using e

lemma map_zero (g : H → H) (hg : ∀ a b, g (M.add a b) = M.add (g a) (g b)) :
    g M.zero = M.zero :=
  add_cancel_zero M _ ((hg _ _).symm.trans (congrArg g (M.zero_add _)))

lemma zero_scalar (x : H) : M.smul R.zero x = M.zero :=
  add_cancel_zero M _ ((M.add_smul _ _ _).symm.trans (congrArg (fun r => M.smul r x) (R.zero_add _)))

lemma sum_map (g : H → H) (hg : ∀ a b, g (M.add a b) = M.add (g a) (g b))
    {n : Nat} (f : Fin n → H) : g (msum M f) = msum M (fun i => g (f i)) := by
  induction n with
  | zero => exact map_zero M g hg
  | succ n ih => simp only [msum, hg, ih]

lemma sum_zero (n : Nat) : msum M (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [msum, ih, M.zero_add]

lemma sum_single {n : Nat} (f : Fin n → H) (i : Fin n) (hf : ∀ j, j ≠ i → f j = M.zero) :
    msum M f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i hf
    · intro h
      change M.add (msum M (fun j => f j.castSucc)) (f (Fin.last n)) = _
      have e : (fun j : Fin n => f j.castSucc) = fun _ => M.zero :=
        funext fun j => h _ (Fin.castSucc_ne_last _)
      rw [e, sum_zero, M.zero_add]
    · intro h
      change M.add (msum M (fun k => f k.castSucc)) (f (Fin.last n)) = f j.castSucc
      rw [ih _ j (fun k hk => h _ (fun e => hk (Fin.castSucc_injective _ e))),
        h _ (Ne.symm (Fin.castSucc_ne_last j)), M.add_comm, M.zero_add]

lemma coeff {m : Nat} (P : FinitePVM M m) (c : Fin m → K) (a : H) (i : Fin m) :
    P.proj i (msum M (fun j => M.smul (c j) (P.proj j a))) = M.smul (c i) (P.proj i a) := by
  rw [sum_map M _ (P.proj_add i)]
  trans P.proj i (M.smul (c i) (P.proj i a))
  · apply sum_single
    intro j hj
    rw [P.proj_smul, P.proj_orth _ _ _ (Ne.symm hj), map_zero M _ (M.smul_add _)]
  · rw [P.proj_smul, P.proj_idem]

lemma finitePart (Alg : CommAlgData R A) (m : Nat) (F : FourierData (Γ := Fin m) Alg)
    (P : FinitePVM M m) (π : AlgRep Alg M) (hne : R.one ≠ R.zero)
    (ht : ∀ c x, M.smul c x = M.zero → c = R.zero ∨ x = M.zero)
    (ha : ∀ f a, π.act f a = integratedAction F P f a)
    (hb : ∀ i, ∃ e, F.ft e i = R.one ∧ ∀ j, j ≠ i → F.ft e j = R.zero) :
    (∀ a i, ArvesonSpec F π a i ↔ P.proj i a ≠ M.zero) ∧
    (∀ E a, ArvesonSubspace F π (fun i => E i = true) a ↔ pvmSubset P E a = a) := by
  have spec : ∀ a i, ArvesonSpec F π a i ↔ P.proj i a ≠ M.zero := by
    intro a i
    constructor
    · intro hs h
      obtain ⟨e, ei, ej⟩ := hb i
      apply hne
      rw [← ei]
      apply hs e
      change π.act e a = M.zero
      rw [ha]
      unfold integratedAction
      have hz : (fun j => M.smul (F.ft e j) (P.proj j a)) = (fun _ => M.zero) := by
        funext j
        by_cases eq : j = i
        · subst j
          rw [h, map_zero M _ (M.smul_add _)]
        · rw [ej _ eq, zero_scalar]
      rw [hz, sum_zero]
    · intro hi f hf
      change π.act f a = M.zero at hf
      rw [ha] at hf
      have e := congrArg (P.proj i) hf
      change P.proj i (msum M _) = P.proj i M.zero at e
      rw [coeff, map_zero M _ (P.proj_add _)] at e
      exact (ht _ _ e).resolve_right hi
  refine ⟨spec, fun E a => ⟨?_, ?_⟩⟩
  · intro hs
    unfold pvmSubset
    refine Eq.trans (congrArg (fun f : Fin m → H => msum M f) ?_) (P.sum_proj a)
    funext i
    cases h : E i with
    | true => simp only [h, if_true]
    | false =>
      have hz : P.proj i a = M.zero := by
        by_contra hn
        have := hs i ((spec _ _).2 hn)
        simp [h] at this
      simp [h, hz]
  · intro he i hi
    have hn := (spec _ _).1 hi
    by_contra hb
    apply hn
    unfold pvmSubset at he
    rw [← he, sum_map M _ (P.proj_add i)]
    have hz : (fun j => P.proj i (if E j then P.proj j a else M.zero)) = fun _ => M.zero := by
      funext j
      by_cases hj : i = j
      · subst j
        simp [hb, map_zero M _ (P.proj_add i)]
      · split
        · exact P.proj_orth _ _ _ hj
        · exact map_zero M _ (P.proj_add i)
    rw [hz, sum_zero]

set_option maxHeartbeats 1000000 in
lemma z2Part (half : K) (hh : R.mul half (R.add R.one R.one) = R.one)
    (hn : R.one ≠ R.zero) (hd : ∀ x y, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) :
    ∃ (F : FourierData (Γ := Fin 2) (z2Alg R)) (P : FinitePVM (vec2Mod R) 2)
      (π : AlgRep (z2Alg R) (vec2Mod R)),
      (∀ f γ, F.ft f γ = z2FourierVal R f γ) ∧
      (∀ γ v, P.proj γ v = z2Proj R half γ v) ∧
      (∀ f v, π.act f v = z2SwapAct R f v) ∧
      (∀ f v, π.act f v = integratedAction F P f v) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.one) γ ↔ γ = ⟨0, by omega⟩) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.neg R.one) γ ↔ γ = ⟨1, by omega⟩) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.zero) γ) := by
  letI := ringOf R
  change half * (1 + 1) = 1 at hh
  change (1 : K) ≠ 0 at hn
  have rops : (∀ x y : K, R.add x y = x + y) ∧ (∀ x y : K, R.mul x y = x * y) ∧
      (∀ x : K, R.neg x = -x) ∧ R.zero = (0 : K) ∧ R.one = (1 : K) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  let F : FourierData (Γ := Fin 2) (z2Alg R) :=
    ⟨z2FourierVal R, by intro i; fin_cases i <;> dsimp [z2FourierVal, z2Alg] <;> simp only [rops] <;> ring,
      by intro f g i; fin_cases i <;> dsimp [z2FourierVal, z2Alg] <;> simp only [rops] <;> ring,
      by intro c f i; fin_cases i <;> dsimp [z2FourierVal, z2Alg] <;> simp only [rops] <;> ring,
      by intro f g i; fin_cases i <;> dsimp [z2FourierVal, z2Alg] <;> simp only [rops] <;> ring⟩
  let P : FinitePVM (vec2Mod R) 2 :=
    ⟨z2Proj R half,
      by intro i a b; fin_cases i <;> apply Prod.ext <;> dsimp [z2Proj, vec2Mod] <;> simp only [rops] <;> ring,
      by intro i c a; fin_cases i <;> apply Prod.ext <;> dsimp [z2Proj, vec2Mod] <;> simp only [rops] <;> ring,
      by intro i a; fin_cases i <;> apply Prod.ext <;> dsimp [z2Proj, vec2Mod] <;> simp only [rops] <;>
           first | linear_combination (half * (a.1 + a.2)) * hh |
             linear_combination (half * (a.1 - a.2)) * hh |
             linear_combination (half * (a.2 - a.1)) * hh,
      by intro i j a h; fin_cases i <;> fin_cases j <;> first | contradiction |
           (apply Prod.ext <;> dsimp [z2Proj, vec2Mod] <;> simp only [rops] <;> ring),
      by intro a; apply Prod.ext <;> dsimp [msum, vec2Mod, z2Proj] <;> simp only [rops] <;>
           first | linear_combination a.1 * hh | linear_combination a.2 * hh⟩
  let π : AlgRep (z2Alg R) (vec2Mod R) :=
    ⟨z2SwapAct R,
      by intro a; apply Prod.ext <;> dsimp [z2SwapAct, z2Alg, vec2Mod] <;> simp only [rops] <;> ring,
      by intro f g a; apply Prod.ext <;> dsimp [z2SwapAct, z2Alg, vec2Mod] <;> simp only [rops] <;> ring,
      by intro c f a; apply Prod.ext <;> dsimp [z2SwapAct, z2Alg, vec2Mod] <;> simp only [rops] <;> ring,
      by intro f g a; apply Prod.ext <;> dsimp [z2SwapAct, z2Alg, vec2Mod] <;> simp only [rops] <;> ring,
      by intro f a b; apply Prod.ext <;> dsimp [z2SwapAct, vec2Mod] <;> simp only [rops] <;> ring,
      by intro f c a; apply Prod.ext <;> dsimp [z2SwapAct, vec2Mod] <;> simp only [rops] <;> ring⟩
  have hact : ∀ f v, π.act f v = integratedAction F P f v := by
    intro f v
    apply Prod.ext <;> dsimp [π, F, P, integratedAction, msum, z2SwapAct, z2Proj, z2FourierVal, vec2Mod] <;> simp only [rops] <;>
      first | linear_combination -(f 0 * v.1 + f 1 * v.2) * hh |
        linear_combination -(f 0 * v.2 + f 1 * v.1) * hh
  have hbump : ∀ i : Fin 2, ∃ e : Fin 2 → K, F.ft e i = R.one ∧ ∀ j, j ≠ i → F.ft e j = R.zero := by
    intro i
    refine ⟨fun j => if j.val = 0 then half else if i.val = 0 then half else -half, ?_, ?_⟩
    · fin_cases i <;> dsimp [F, z2FourierVal] <;> simp only [rops] <;> linear_combination hh
    · intro j hj
      fin_cases i <;> fin_cases j <;> first | contradiction | (dsimp [F, z2FourierVal]; simp only [rops]; ring)
  have ht : ∀ c x, (vec2Mod R).smul c x = (vec2Mod R).zero → c = R.zero ∨ x = (vec2Mod R).zero := by
    intro c x h
    by_cases hc : c = R.zero
    · exact Or.inl hc
    · exact Or.inr (Prod.ext ((hd _ _ (congrArg Prod.fst h)).resolve_left hc)
        ((hd _ _ (congrArg Prod.snd h)).resolve_left hc))
  have hs := (finitePart (vec2Mod R) (z2Alg R) 2 F P π hn ht hact hbump).1
  refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hact, ?_, ?_, ?_⟩
  · intro i
    rw [hs]
    fin_cases i
    · simp only [eq_self, iff_true]
      intro h
      exact hn (hh.symm.trans (congrArg Prod.fst h))
    · refine ⟨fun h => False.elim (h (Prod.ext ?_ ?_)), fun h => ?_⟩
      · dsimp [P, z2Proj, vec2Mod]; simp only [rops]; ring
      · dsimp [P, z2Proj, vec2Mod]; simp only [rops]; ring
      · cases h
  · intro i
    rw [hs]
    fin_cases i
    · refine ⟨fun h => False.elim (h (Prod.ext ?_ ?_)), fun h => ?_⟩
      · dsimp [P, z2Proj, vec2Mod]; simp only [rops]; ring
      · dsimp [P, z2Proj, vec2Mod]; simp only [rops]; ring
      · cases h
    · simp only [eq_self, iff_true]
      intro h
      apply hn
      have e := congrArg Prod.fst h
      dsimp [P, z2Proj, vec2Mod] at e <;> simp only [rops] at e
      linear_combination e - hh
  · intro i
    rw [hs]
    intro h
    have e := congrArg Prod.fst h
    fin_cases i <;> dsimp [P, z2Proj, vec2Mod] at e <;> simp only [rops] at e <;>
      exact hn (by linear_combination -hh + (1 + 1) * e)

end OMA.P_mo_202654

open OMA.P_mo_202654

theorem OMA.solution : type_of% @OMA.S_mo_202654.main := by
  classical
  refine ⟨?_, fun _ _ _ R Alg M m F P π => finitePart M Alg m F P π, ?_, fun _ _ _ => z2Part _⟩
  · intro K A H Γ R Alg M F π
    have hz (f : A) : π.act f M.zero = M.zero := map_zero M _ (π.act_add_vec f)
    refine ⟨fun a => ⟨π.act_zero a, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro f g hf hg
      show π.act (Alg.mod.add f g) a = M.zero
      rw [π.act_add_alg, show π.act f a = _ from hf, show π.act g a = _ from hg, M.zero_add]
    · intro c f hf
      show π.act (Alg.mod.smul c f) a = M.zero
      rw [π.act_smul_alg, show π.act f a = _ from hf, map_zero M _ (M.smul_add c)]
    · intro f g hg
      show π.act (Alg.mul f g) a = M.zero
      rw [π.act_mul, show π.act g a = _ from hg, hz]
    · intro hd a b i hs
      by_contra h
      unfold ArvesonSpec at h
      push Not at h
      obtain ⟨f, hf, nf⟩ := h.1
      obtain ⟨g, hg, ng⟩ := h.2
      have e := hs (Alg.mul f g) (by
        show π.act (Alg.mul f g) (M.add a b) = M.zero
        rw [π.act_add_vec, π.act_mul f g b, show π.act g b = _ from hg, hz, Alg.mul_comm,
          π.act_mul, show π.act f a = _ from hf, hz, M.zero_add])
      rw [F.ft_mul] at e
      exact (hd _ _ e).elim nf ng
    · intro h a i hs f hf
      apply hs f
      show π.act f (π.act h a) = M.zero
      rw [← π.act_mul, Alg.mul_comm, π.act_mul, show π.act f a = _ from hf, hz]
    · intro U V hV hU hv hu a i
      have e (f : A) : AnnIdeal π (U a) f ↔ AnnIdeal π a f := by
        unfold AnnIdeal
        rw [hU]
        exact ⟨fun h => (hV _).symm.trans ((congrArg V h).trans hv), fun h => (congrArg U h).trans hu⟩
      exact ⟨fun h f hf => h f ((e f).2 hf), fun h f hf => h f ((e f).1 hf)⟩
    · intro E D
      exact ⟨fun h a ha i hi => h i (ha i hi), fun a =>
        ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
          fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩⟩
  · intro K A H Γ R Alg M F π P E hl hr a ha i hi
    by_contra h
    obtain ⟨f, hf, hn⟩ := hr i h
    apply hn (hi f ?_)
    change π.act f a = M.zero
    rw [← ha]
    exact hl f a hf
