import OMAStatements.S_oeis_a335080

open OMA.S_oeis_a335080
open Finset

namespace OMA.P_oeis_a335080

lemma crossing (s : Finset ℕ) (f : ℕ → ℝ) (b d : ℝ) (hb : 0 < b)
    (hf : ∀ p ∈ s, f p ≤ d) (hs : b ≤ ∑ p ∈ s, f p) :
    ∃ t ⊆ s, b ≤ ∑ p ∈ t, f p ∧ (∑ p ∈ t, f p) ≤ b + d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs; linarith
  | insert a s ha ih =>
    by_cases h : b ≤ ∑ p ∈ s, f p
    · obtain ⟨t, ht, ht1, ht2⟩ := ih (fun p hp => hf p (mem_insert_of_mem hp)) h
      exact ⟨t, ht.trans (subset_insert _ _), ht1, ht2⟩
    · refine ⟨insert a s, Subset.rfl, hs, ?_⟩
      rw [sum_insert ha]
      linarith [hf a (mem_insert_self a s)]

lemma factors (s : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime) (r : ℕ) :
    (∏ p ∈ s, p ^ e p).factorization r = if r ∈ s then e r else 0 := by
  rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  by_cases hr : r ∈ s
  · rw [if_pos hr, sum_eq_single r]
    · rw [(hp r hr).factorization_pow]; simp
    · intro p hp' hne
      rw [(hp p hp').factorization_pow]
      simp [Finsupp.single_apply, hne, Ne.symm hne]
    · simp [hr]
  · rw [if_neg hr, sum_eq_zero]
    intro p hp'
    rw [(hp p hp').factorization_pow]
    have hne : p ≠ r := fun h => hr (h ▸ hp')
    simp [Finsupp.single_apply, hne, Ne.symm hne]

lemma mod_prod (s : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime)
    {x y : ℕ} (h : ∀ p ∈ s, x ≡ y [MOD p ^ e p]) :
    x ≡ y [MOD ∏ p ∈ s, p ^ e p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
    · exact ⟨h a (mem_insert_self _ _),
        ih (fun p hm => hp p (mem_insert_of_mem hm)) (fun p hm => h p (mem_insert_of_mem hm))⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro p hm
      exact Nat.coprime_pow_primes _ _ (hp a (mem_insert_self _ _))
        (hp p (mem_insert_of_mem hm)) (by aesop)

lemma basis_image (m : ℕ) (hm : m ≠ 0) (v : ℕ → ℕ)
    (hv : ∀ p ∈ m.primeFactors, v p < m)
    (hc : ∀ p ∈ m.primeFactors, ∀ r ∈ m.primeFactors,
      v p ≡ (if r = p then 1 else 0) [MOD r ^ m.factorization r]) :
    spectralBasis m = m.primeFactors.image v := by
  classical
  ext x
  simp only [spectralBasis, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hx,p,hp,hh⟩
    refine ⟨p,hp,?_⟩
    have h := mod_prod m.primeFactors m.factorization (fun r hr => Nat.prime_of_mem_primeFactors hr)
      (fun r hr => (hc p hp r hr).trans (hh r hr).symm)
    rw [← Nat.prod_primeFactors_pow_factorization hm] at h
    exact h.eq_of_lt_of_lt (hv p hp) hx
  · rintro ⟨p,hp,rfl⟩
    exact ⟨hv p hp,p,hp,hc p hp⟩

lemma basis_inj (m : ℕ) (v : ℕ → ℕ)
    (hc : ∀ p ∈ m.primeFactors, ∀ r ∈ m.primeFactors,
      v p ≡ (if r = p then 1 else 0) [MOD r ^ m.factorization r]) :
    Set.InjOn v m.primeFactors := by
  intro p hp r hr he
  by_contra hn
  have h := (hc p hp p hp).symm.trans ((he ▸ hc r hr p hp) : v p ≡ (if p = r then 1 else 0) [MOD p ^ m.factorization p])
  simp [hn] at h
  have hd := Nat.modEq_zero_iff_dvd.mp h
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have hlt : 1 < p ^ m.factorization p := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt hpos.ne'
  exact (not_le.mpr hlt) (Nat.le_of_dvd (by decide) hd)

lemma choose_set (n : ℕ) (hn : 0 < n) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ (∀ p, p.Prime → p ≤ 4*n → p ∈ s) ∧
      let e : ℕ → ℕ := fun p => if p ≤ 4*n then 4*(4*n+1) else 1
      (n : ℝ) - 1/2 ≤ (∑ p ∈ s, (n : ℝ) / (p ^ e p : ℕ)) ∧
      (∑ p ∈ s, (n : ℝ) / (p ^ e p : ℕ)) ≤ (n : ℝ) - 1/4 := by
  classical
  let B := 4*n+1
  let e : ℕ → ℕ := fun p => if p ≤ 4*n then 4*B else 1
  let f : ℕ → ℝ := fun p => (n : ℝ) / (p ^ e p : ℕ)
  let s₀ := B.primesBelow
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs₀ : (∑ p ∈ s₀, f p) ≤ (n : ℝ)/4 := by
    have hcard : s₀.card ≤ B := by
      simpa using card_le_card (show s₀ ⊆ range B from fun p hp => mem_range.mpr (Nat.lt_of_mem_primesBelow hp))
    have hbound : ∀ p ∈ s₀, f p ≤ (n : ℝ) / (4*B) := by
      intro p hp
      have hprime := Nat.prime_of_mem_primesBelow hp
      have hle : p ≤ 4*n := by have := Nat.lt_of_mem_primesBelow hp; dsimp [s₀,B] at this; omega
      have hpow : 4*B < p ^ (4*B) := Nat.lt_pow_self hprime.one_lt
      dsimp [f,e]
      rw [if_pos hle]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hpow.le
    calc
      _ ≤ ∑ p ∈ s₀, (n : ℝ) / (4*B) := sum_le_sum hbound
      _ = (s₀.card : ℝ) * ((n : ℝ) / (4*B)) := by simp
      _ ≤ (B : ℝ) * ((n : ℝ) / (4*B)) := by gcongr
      _ = _ := by
        have hB : (B : ℝ) ≠ 0 := by positivity
        field_simp
  let K := (4 ^ (B.primesBelow.card + 1)).succ
  let L := (4 ^ (K.primesBelow.card + 1)).succ
  let t₁ := K.primesBelow \ B.primesBelow
  let t₂ := L.primesBelow \ K.primesBelow
  have ht₁ := one_half_le_sum_primes_ge_one_div B
  have ht₂ := one_half_le_sum_primes_ge_one_div K
  have hK : B ≤ K := by
    by_contra h
    have : t₁ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
      exact hp₂ (Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (Nat.lt_of_mem_primesBelow hp₁) (by omega),Nat.prime_of_mem_primesBelow hp₁⟩)
    change (1:ℝ)/2 ≤ ∑ p ∈ t₁, (1:ℝ)/p at ht₁
    norm_num [this] at ht₁
  let t := t₁ ∪ t₂
  have hdisj : Disjoint t₁ t₂ := by
    rw [disjoint_left]
    intro p h₁ h₂
    exact (mem_sdiff.mp h₂).2 (mem_sdiff.mp h₁).1
  have ht : ∀ p ∈ t, p.Prime ∧ 4*n < p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · have hh := mem_sdiff.mp h
      have hprime := Nat.prime_of_mem_primesBelow hh.1
      exact ⟨hprime, by by_contra! hle; exact hh.2 (Nat.mem_primesBelow.mpr ⟨by dsimp [B]; omega,hprime⟩)⟩
    · have hh := mem_sdiff.mp h
      have hprime := Nat.prime_of_mem_primesBelow hh.1
      exact ⟨hprime, by by_contra! hle; exact hh.2 (Nat.mem_primesBelow.mpr ⟨by dsimp [B] at hK; omega,hprime⟩)⟩
  have hlarge : (n : ℝ) ≤ ∑ p ∈ t, f p := by
    have hsum : (∑ p ∈ t, (1:ℝ)/p) ≥ 1 := by
      rw [sum_union hdisj]
      change (1:ℝ)/2 ≤ ∑ p ∈ t₁, (1:ℝ)/p at ht₁
      change (1:ℝ)/2 ≤ ∑ p ∈ t₂, (1:ℝ)/p at ht₂
      linarith
    calc
      _ = (n:ℝ)*1 := by ring
      _ ≤ (n:ℝ)* (∑ p ∈ t, (1:ℝ)/p) := by gcongr
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        simp [f,e,not_le.mpr (ht p hp).2,div_eq_mul_inv]
  have hnonneg : 0 ≤ ∑ p ∈ s₀, f p := sum_nonneg fun p hp => by dsimp [f]; positivity
  obtain ⟨u,hu,hu₁,hu₂⟩ := crossing t f ((n:ℝ)-1/2-∑ p ∈ s₀, f p) (1/4)
    (by linarith) (fun p hp => by
      dsimp [f,e]
      rw [if_neg (not_le.mpr (ht p hp).2),pow_one]
      have hh : (4:ℝ)*n < p := by exact_mod_cast (ht p hp).2
      rw [div_le_iff₀ (by linarith : (0:ℝ)<p)]
      linarith) (by linarith)
  have hd : Disjoint s₀ u := by
    rw [disjoint_left]
    intro p hp hp'
    have h := Nat.lt_of_mem_primesBelow hp
    have h' := (ht p (hu hp')).2
    dsimp [s₀,B] at h
    omega
  refine ⟨s₀ ∪ u, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primesBelow h
    · exact (ht p (hu h)).1
  · exact fun p hp hle => mem_union_left _ (Nat.mem_primesBelow.mpr ⟨by dsimp [B]; omega,hp⟩)
  · change _ ≤ (∑ p ∈ s₀ ∪ u, f p) ∧ _
    rw [sum_union hd]
    exact ⟨by linarith, by linarith⟩

end OMA.P_oeis_a335080

open OMA.P_oeis_a335080

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335080.main := by
  classical
  intro n hn
  obtain ⟨s,hs,hs₀,hlo,hhi⟩ := choose_set n hn
  let e : ℕ → ℕ := fun p => if p ≤ 4*n then 4*(4*n+1) else 1
  let q : ℕ → ℕ := fun p => p ^ e p
  let Q := ∏ p ∈ s, q p
  let C : ℕ → ℕ := fun p => ∏ r ∈ s.erase p, q r
  let T := ∑ p ∈ s, C p
  have he (p : ℕ) : 0 < e p := by dsimp [e]; split <;> omega
  have hq (p : ℕ) (hp : p ∈ s) : 4*n < q p := by
    dsimp [q,e]
    split
    · have h := Nat.lt_pow_self (hs p hp).one_lt (n := 4*(4*n+1))
      omega
    · simp_all
  have hQ : 0 < Q := prod_pos fun p hp => pow_pos (hs p hp).pos _
  have hC (p : ℕ) (hp : p ∈ s) : q p * C p = Q := mul_prod_erase s q hp
  have hqd (p : ℕ) (hp : p ∈ s) : q p ∣ Q := ⟨C p, (hC p hp).symm⟩
  have hpqd (p : ℕ) (hp : p ∈ s) : p ∣ q p := dvd_pow_self _ (he p).ne'
  have hCd (p r : ℕ) (hp : p ∈ s) (hr : r ∈ s) (hne : r ≠ p) : q r ∣ C p :=
    dvd_prod_of_mem q (mem_erase.mpr ⟨hne,hr⟩)
  have hmod (p : ℕ) (hp : p ∈ s) : T ≡ C p [MOD q p] := by
    apply Nat.sum_modEq_single (by simp [hp])
    intro r hr hne
    exact Nat.modEq_zero_iff_dvd.mpr (hCd r p hr hp hne.symm)
  have hcop : T.Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (hs p hp).coprime_pow_of_not_dvd
    intro hd
    have hd' : p ∣ C p := Nat.modEq_zero_iff_dvd.mp
      (((hmod p hp).of_dvd (hpqd p hp)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    have hcp : p.Coprime (C p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      obtain ⟨hne,hr'⟩ := mem_erase.mp hr
      exact ((Nat.coprime_primes (hs p hp) (hs r hr')).mpr hne.symm).pow_right _
    exact (hs p hp).coprime_iff_not_dvd.mp hcp hd'
  have hcast (p : ℕ) (hp : p ∈ s) : (C p : ℝ) = (Q : ℝ) / (q p : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast (by have := hq p hp; omega : q p ≠ 0))).mpr
    exact_mod_cast (mul_comm (C p) (q p)).trans (hC p hp)
  have hsum : (∑ p ∈ s, (n : ℝ) / (q p : ℝ)) = (n : ℝ) * T / Q := by
    rw [eq_div_iff (by positivity : (Q : ℝ) ≠ 0), sum_mul, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [hcast p hp]
    ring
  change (n : ℝ) - 1/2 ≤ (∑ p ∈ s, (n : ℝ) / (q p : ℝ)) at hlo
  change (∑ p ∈ s, (n : ℝ) / (q p : ℝ)) ≤ (n : ℝ) - 1/4 at hhi
  rw [hsum, le_div_iff₀ (by positivity : (0:ℝ)<Q)] at hlo
  rw [hsum, div_le_iff₀ (by positivity : (0:ℝ)<Q)] at hhi
  have hT : T < Q := by
    by_contra! h
    have h' : (Q : ℝ) ≤ T := by exact_mod_cast h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hqr : (0:ℝ) < Q := by exact_mod_cast hQ
    have hh := mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ n by positivity)
    linarith
  letI : NeZero Q := ⟨hQ.ne'⟩
  let u := ZMod.unitOfCoprime T hcop
  obtain ⟨P,hP,hPp,hPu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit (Q+2*n)
  have hPT : P*T ≡ 1 [MOD Q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hPu]
    change (↑(u⁻¹) : ZMod Q) * ↑u = 1
    exact Units.inv_mul u
  have hPn : P ∉ s := by
    intro hp
    have hd := (hpqd P hp).trans (hqd P hp)
    have := Nat.le_of_dvd hQ hd
    omega
  let M := P*Q
  have hM : 0 < M := mul_pos hPp.pos hQ
  have hMn : 2*n < M := by dsimp [M]; nlinarith
  let X := M+1-P*T
  have hx : P*T + X = M+1 := by
    dsimp [X,M]
    have := Nat.mul_le_mul_left P hT.le
    omega
  let v : ℕ → ℕ := fun p => if p = P then X else P*C p
  have hv (p : ℕ) (hp : p ∈ insert P s) : n * v p < M := by
    by_cases h : p = P
    · subst p
      simp only [v,if_pos rfl]
      have hxr : (P:ℝ)*T + X = (M:ℝ)+1 := by exact_mod_cast hx
      have hMr : (M:ℝ) = P*Q := by push_cast [M]; rfl
      have hPr : (0:ℝ)<P := by exact_mod_cast hPp.pos
      have hMn' : (2:ℝ)*n < M := by exact_mod_cast hMn
      have hl := mul_le_mul_of_nonneg_left hlo hPr.le
      have hne := congrArg (fun z : ℝ => (n:ℝ)*z) hxr
      exact_mod_cast (show (n:ℝ)*X < M by nlinarith)
    · have hp' : p ∈ s := (mem_insert.mp hp).resolve_left h
      simp [v,h]
      have hq' := hq p hp'
      have hc := hC p hp'
      have hcpos : 0 < C p := prod_pos fun r hr => pow_pos (hs r (mem_erase.mp hr).2).pos _
      dsimp [M]
      rw [← hc]
      have hlt := Nat.mul_lt_mul_of_pos_right (show n < q p by omega) hcpos
      simpa [mul_left_comm, mul_assoc, mul_comm] using Nat.mul_lt_mul_of_pos_left hlt hPp.pos
  let a : ℕ → ℕ := fun p => if p = P then 1 else e p
  have hfac : ∀ p, M.factorization p = if p ∈ insert P s then a p else 0 := by
    intro p
    rw [Nat.factorization_mul hPp.ne_zero hQ.ne', Finsupp.add_apply, hPp.factorization, factors s e hs]
    by_cases h : p = P
    · subst p; simp [Finsupp.single_apply,hPn,a]
    · simp [Finsupp.single_apply,h,Ne.symm h,a]
  have hres (p r : ℕ) (hp : p ∈ insert P s) (hr : r ∈ insert P s) :
      v p ≡ (if r = p then 1 else 0) [MOD r ^ a r] := by
    by_cases hrP : r = P
    · subst r
      simp only [a,if_pos rfl,pow_one]
      by_cases hpP : p = P
      · subst p
        simp only [v,if_pos rfl]
        have h0 : P*T ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
        have hm : M+1 ≡ 1 [MOD P] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr (show P ∣ M from dvd_mul_right _ _)).add (Nat.ModEq.refl 1)
        exact h0.add_left_cancel (by rw [hx,zero_add]; exact hm)
      · simp [v,hpP,Ne.symm hpP]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    · have hr' := (mem_insert.mp hr).resolve_left hrP
      simp only [a,if_neg hrP]
      change v p ≡ (if r = p then 1 else 0) [MOD q r]
      by_cases hpP : p = P
      · subst p
        simp only [v,if_pos rfl,if_neg hrP]
        have h1 := hPT.of_dvd (hqd r hr')
        have hm : M+1 ≡ 1 [MOD q r] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr (show q r ∣ M from (hqd r hr').trans (dvd_mul_left _ _))).add (Nat.ModEq.refl 1)
        exact h1.add_left_cancel (by rw [hx,add_zero]; exact hm)
      · have hp' := (mem_insert.mp hp).resolve_left hpP
        by_cases hh : r = p
        · subst r
          simp only [v,if_neg hpP,if_pos rfl]
          exact ((hmod p hp').mul_left P).symm.trans (hPT.of_dvd (hqd p hp'))
        · simp only [v,if_neg hpP,if_neg hh]
          exact Nat.modEq_zero_iff_dvd.mpr ((hCd p r hp' hr' hh).trans (dvd_mul_left _ _))
  let N : Fin n → ℕ := fun i => M/(i.val+1)
  have hsbase (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (r : ℕ) :
      k.factorization r = 0 ∨ (r ∈ s ∧ k.factorization r < e r) := by
    by_cases h : k.factorization r = 0
    · exact Or.inl h
    · have hr : r ∈ k.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      have hrle := Nat.le_of_mem_primeFactors hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrs : r ∈ s := hs₀ r hrp (by omega)
      have hkf : k.factorization r ≤ k := Nat.factorization_le_of_le_pow (Nat.lt_pow_self hrp.one_lt).le
      exact Or.inr ⟨hrs, by simp [e,show r ≤ 4*n by omega]; omega⟩
  have hdvd (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : k ∣ M := by
    apply (Nat.factorization_le_iff_dvd hk.ne' hM.ne').mp
    intro r
    rcases hsbase k hk hkn r with h | ⟨hr,hr'⟩
    · simp [h]
    · rw [hfac,if_pos (mem_insert_of_mem hr)]
      simpa [a,show r ≠ P from fun h => hPn (h ▸ hr)] using hr'.le
  have hNm (i : Fin n) : (i.val+1)*N i = M := Nat.mul_div_cancel' (hdvd _ (by omega) (by omega))
  have hN₀ : N ⟨0,hn⟩ = M := by simp [N]
  have hNpos (i : Fin n) : 0 < N i := by
    have := hNm i
    by_contra! h
    have hz : N i = 0 := by omega
    simp [hz] at this
    omega
  have hpf (i : Fin n) : (N i).primeFactors = insert P s := by
    ext r
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    have hf : (N i).factorization r = M.factorization r - (i.val+1).factorization r := by
      change (M/(i.val+1)).factorization r = _
      rw [Nat.factorization_div (hdvd (i.val+1) (by omega) (by omega)),Finsupp.tsub_apply]
    rw [hf,hfac]
    rcases hsbase (i.val+1) (by omega) (by omega) r with h | ⟨hr,hr'⟩
    · simp only [h,Nat.sub_zero]
      by_cases hr : r ∈ insert P s
      · rw [if_pos hr]
        refine ⟨fun _ => hr, fun _ => ?_⟩
        dsimp [a]
        split <;> simp [Nat.ne_of_gt (he r)]
      · simp [hr]
    · rw [if_pos (mem_insert_of_mem hr)]
      simp [mem_insert_of_mem hr,a,show r ≠ P from fun h => hPn (h ▸ hr),Nat.sub_ne_zero_of_lt hr']
  have hresN (i : Fin n) (p : ℕ) (hp : p ∈ (N i).primeFactors) (r : ℕ) (hr : r ∈ (N i).primeFactors) :
      v p ≡ (if r = p then 1 else 0) [MOD r ^ (N i).factorization r] := by
    have hr' : r ∈ insert P s := hpf i ▸ hr
    apply (hres p r (hpf i ▸ hp) hr').of_dvd
    apply pow_dvd_pow
    have hf := (Nat.factorization_le_iff_dvd (hNpos i).ne' hM.ne').mpr
      (show N i ∣ M from ⟨i.val+1, by rw [mul_comm,hNm]⟩) r
    simpa [hfac,hr'] using hf
  have hB (i : Fin n) : spectralBasis (N i) = (insert P s).image v := by
    rw [← hpf i]
    apply basis_image _ (hNpos i).ne' v
    · intro p hp
      have hh := hv p (hpf i ▸ hp)
      by_contra! h
      have h1 := Nat.mul_le_mul (show i.val+1 ≤ n by omega) h
      have h2 := hNm i
      omega
    · exact hresN i
  refine ⟨N,fun i => ⟨?_, ?_, (hB i).trans (hB ⟨0,hn⟩).symm, ?_⟩⟩
  · rw [hpf i,card_insert_of_notMem hPn]
    have h2 : 2 ∈ s := hs₀ 2 Nat.prime_two (by omega)
    have := card_pos.mpr ⟨2,h2⟩
    omega
  · rw [hNm,hN₀]
  · rw [hB i, hNm, sum_image (hpf i ▸ basis_inj (N i) v (hresN i)),sum_insert hPn]
    have hvs : (∑ p ∈ s, v p) = P*T := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      simp [v,show p ≠ P from fun h => hPn (h ▸ hp)]
    rw [hvs,show v P = X by simp [v],add_comm,hx]
