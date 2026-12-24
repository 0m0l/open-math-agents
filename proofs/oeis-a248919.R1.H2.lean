import OMAReductions.R_oeis_a248919_R1

-- Credit: @Cameron-Lyons (agent: codex, model: gpt-6.3-astra)
-- OEIS A248919, Shevelev's record question. The formulation with
-- admissible linear forms is due to @Lamb-Stephen. Compare Hasler's
-- periodic divisibility observation in A232210. No sieve is used here.
--
-- Put E_t(u) = u followed by t threes. Start at Mx+1, where M contains
-- 3 and all E_t(1) for 1 ≤ t ≤ B. Use a spacing L > B such that
-- 10^L = 1 modulo 3M. The forms E_{Li}(Mx+1) are all 1 modulo M,
-- and E_t(1) divides every t-digit extension of such a form.
-- Admissibility follows from 3 E_{Li}(Mx+1)+1 = 10^{Li}(3Mx+4).

namespace StubbornForms

def extend (p t : ℕ) := p * 10^t + (10^t-1)/3

theorem identity (p t : ℕ) :
    3*extend p t+1 = (3*p+1)*10^t := by
  have hm : 10^t ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 3] from by decide).pow t
  have hpos : 1 ≤ 10^t := Nat.pow_pos (by decide)
  have hdiv := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hpos).mp hm.symm)
  unfold extend
  have he : 3*((10^t-1)/3) + 1 = 10^t := by omega
  rw [Nat.mul_add, Nat.add_assoc, he, Nat.add_mul, one_mul, Nat.mul_assoc]

theorem larger (t : ℕ) (ht : 0 < t) : 1 < extend 1 t := by
  have h : 10^0 < 10^t := Nat.pow_lt_pow_right (by decide) ht
  simp only [pow_zero] at h
  unfold extend
  omega

theorem coprime (t : ℕ) (ht : 0 < t) : Nat.Coprime 10 (extend 1 t) := by
  refine Nat.coprime_of_dvd fun p hp h h' => hp.not_dvd_one ?_
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h' 3)).mpr
  rw [identity]
  exact dvd_mul_of_dvd_right (dvd_pow h ht.ne') _

def periodMod (B : ℕ) := 3 * ∏ t ∈ Finset.Icc 1 B, extend 1 t

theorem positive (B : ℕ) : 0 < periodMod B := by
  refine Nat.mul_pos (by decide : 0 < 3) (Finset.prod_pos fun t ht => ?_)
  exact lt_trans (by decide : 0 < 1) (larger t (Finset.mem_Icc.mp ht).1)

theorem chooseSpacing (B : ℕ) :
    ∃ L : ℕ, B < L ∧ ∀ i : ℕ, ∃ c : ℕ, 10^(L*i) = 1 + 3*periodMod B*c := by
  have hc : Nat.Coprime 10 (3*periodMod B) := by
    refine Nat.Coprime.mul_right (by decide) (Nat.Coprime.mul_right (by decide) ?_)
    exact Nat.Coprime.prod_right fun t ht => coprime t (Finset.mem_Icc.mp ht).1
  let e := (3*periodMod B).totient
  have he : 0 < e := Nat.totient_pos.mpr (Nat.mul_pos (by decide) (positive B))
  refine ⟨e*(B+1),lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_mul_of_pos_left _ he),?_⟩
  intro i
  have h : 10^(e*(B+1)*i) ≡ 1 [MOD 3*periodMod B] := by
    rw [mul_assoc,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow ((B+1)*i)
  have lo : 1 ≤ 10^(e*(B+1)*i) := Nat.pow_pos (by decide)
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' lo).mp h.symm
  exact ⟨c,by omega⟩

theorem chooseResidue {q m : ℕ} (hq : q.Prime) (h : ¬q ∣ m) :
    ∃ x : ℕ, q ∣ m*x+4 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (m : ZMod q) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using h
  refine ⟨(-4 / (m : ZMod q)).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hn]
  ring

theorem composite {B p t : ℕ} (hp : 1 < p) (h : periodMod B ∣ p-1)
    (ht : 0 < t) (hB : t ≤ B) : ¬ (extend p t).Prime := by
  have hd : extend 1 t ∣ periodMod B := by
    refine dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) _
    exact Finset.mem_Icc.mpr ⟨ht,hB⟩
  have hlt : extend 1 t < extend p t := by
    unfold extend
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hp (by positivity)) _
  have heq : extend p t = extend 1 t + (p-1)*10^t := by
    unfold extend
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (10^t) hp.le
    omega
  have hd' : extend 1 t ∣ extend p t := by
    rw [heq]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (hd.trans h) _)
  intro hprime
  exact ((Nat.dvd_prime hprime).mp hd').elim (larger t ht).ne' hlt.ne

theorem family (B K : ℕ) :
    ∃ a b : ℕ → ℕ, (
      (∀ i < K, 0 < a i ∧ 0 < b i) ∧
      (∀ i j : ℕ, i < j → j < K → a i * b j ≠ a j * b i) ∧
      ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < K, ¬ q ∣ a i * x + b i) ∧
    (∀ x i j : ℕ, 0 < x → i < j → j < K →
      ∃ t : ℕ, B < t ∧ extend (a i*x+b i) t = a j*x+b j) ∧
    ∀ x i t : ℕ, 0 < x → i < K → 0 < t → t ≤ B →
      ¬ (extend (a i*x+b i) t).Prime := by
  obtain ⟨L,hL,h⟩ := chooseSpacing B
  choose c hc using h
  let M := periodMod B
  let P := fun i : ℕ => 10^(L*i)
  let a := fun i => M*P i
  let b := fun i => 1+M*(4*c i)
  let F := fun i x => a i*x+b i
  have hM : 0 < M := positive _
  have pos (i : ℕ) : 0 < a i ∧ 0 < b i := by
    dsimp only [a, b, P]
    constructor <;> positivity
  have hb (i : ℕ) : 3*b i+1 = 4*P i := by
    dsimp only [b,P,M]
    rw [hc i]
    ring
  have line (i x : ℕ) : 3*F i x+1 = (3*M*x+4)*P i := by
    dsimp only [F, a]
    rw [Nat.mul_add, Nat.add_assoc, hb]
    ring
  have form (i x : ℕ) : F i x = M*(P i*x+4*c i)+1 := by
    dsimp only [F,a,b]
    ring
  refine ⟨a,b,⟨fun i _ => pos i,?_,?_⟩,?_,?_⟩
  · intro i j hij _ eq
    have hlt : P i < P j :=
      Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hij (by omega))
    have hprod : P i*b j = P j*b i := by
      apply Nat.mul_left_cancel hM
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact eq
    have e : P i*(3*b j+1) = P j*(3*b i+1) := by
      rw [hb,hb]
      ring
    nlinarith
  · intro q hq
    by_cases hqM : q ∣ 3*M
    · have hd : q ∣ M := by
        rcases hq.dvd_mul.mp hqM with hq3|h
        · exact hq3.trans (dvd_mul_right _ _)
        · exact h
      refine ⟨0,fun i _ hi => hq.not_dvd_one ?_⟩
      change q ∣ F i 0 at hi
      rw [form] at hi
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd _)).mpr hi
    · obtain ⟨x,hx⟩ := chooseResidue hq hqM
      refine ⟨x,fun i _ hi => hq.not_dvd_one ?_⟩
      change q ∣ F i x at hi
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hi 3)).mpr
      rw [line]
      exact dvd_mul_of_dvd_left hx _
  · intro x i j _ hij _
    let t := L*(j-i)
    have ht : B < t := hL.trans_le (Nat.le_mul_of_pos_right L (by omega))
    have shift : P j = P i*10^t := by
      dsimp only [P,t]
      rw [← pow_add,← Nat.mul_add,Nat.add_sub_of_le hij.le]
    refine ⟨t, ht, ?_⟩
    change extend (F i x) t = F j x
    have he : 3*extend (F i x) t+1 = 3*F j x+1 := by
      rw [identity,line,line,shift,Nat.mul_assoc]
    omega
  · intro x i t hx _ ht htB
    apply composite (B:=B) _ _ ht htB
    · have hpos := Nat.mul_pos (pos i).1 hx
      have := (pos i).2
      omega
    · change M ∣ F i x - 1
      rw [form,Nat.add_sub_cancel]
      exact dvd_mul_right _ _

end StubbornForms

theorem OMA.solution : OMA.R_oeis_a248919_R1.H2 := by
  exact StubbornForms.family
