import OMAStatements.S_mo_259626

namespace OMA.S_mo_259626


lemma eval_modEq {σ : Type*} (P : MvPolynomial σ ℤ) (q : ℤ) (u v : σ → ℤ)
    (h : ∀ j, u j ≡ v j [ZMOD q]) : MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q] := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; rfl
  | add p r hp hr => simp only [map_add]; exact hp.add hr
  | mul_X p n hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (h n)

noncomputable def cnt (k R q : ℕ) (c : Fin k → ℤ) : ℕ :=
  ((ball k R).filter (fun u => ∀ i, u i % (q:ℤ) = c i)).card

lemma mem_ball {k R : ℕ} {u : Fin k → ℤ} :
    u ∈ ball k R ↔ (∀ i, -(R:ℤ) ≤ u i ∧ u i ≤ R) ∧ ∑ i, u i ^ 2 ≤ (R:ℤ) ^ 2 := by
  unfold ball; simp [Fintype.mem_piFinset]

lemma sum_split {k : ℕ} (v : Fin k → ℤ) (j : Fin k) :
    ∑ i, v i ^ 2 = v j ^ 2 + ∑ i ∈ Finset.univ \ {j}, v i ^ 2 :=
  (Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ j) _).trans (add_comm _ _)

lemma rest_eq {k : ℕ} (u v : Fin k → ℤ) (j : Fin k) (h : ∀ i, i ≠ j → u i = v i) :
    ∑ i ∈ Finset.univ \ {j}, u i ^ 2 = ∑ i ∈ Finset.univ \ {j}, v i ^ 2 :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (by simpa using hi)])

lemma step (k R q : ℕ) (hq : 0 < q) (c : Fin k → ℤ) (j : Fin k) (r : ℤ) (hr0 : 0 ≤ r)
    (hrq : r < q) :
    cnt k R q c ≤ cnt k R q (Function.update c j r) + (2*R+1)^(k-1) := by
  classical
  set d : ℤ := (r - c j) % q with hd
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hdq : d < q := Int.emod_lt_of_pos _ hq'
  set Tc := (ball k R).filter (fun u => ∀ i, u i % (q:ℤ) = c i) with hTc
  let φ : (Fin k → ℤ) → (Fin k → ℤ) := fun u => Function.update u j (u j + d)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Tc)
    (fun u => φ u ∈ ball k R)
  have hA : (Tc.filter (fun u => φ u ∈ ball k R)).card ≤
      cnt k R q (Function.update c j r) := by
    unfold cnt
    apply Finset.card_le_card_of_injOn φ
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, hTc] at hu ⊢
      refine ⟨hu.2, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [φ, Function.update_self]
        have h1 : u i % q = c i := hu.1.2 i
        have h1' : u i ≡ c i [ZMOD q] := by
          unfold Int.ModEq; rw [← h1, Int.emod_emod]
        have : (u i + d) ≡ r [ZMOD q] := by
          calc u i + d ≡ c i + (r - c i) [ZMOD q] := Int.ModEq.add h1' (Int.mod_modEq _ _)
            _ = r := by ring
        rw [this]; exact Int.emod_eq_of_lt hr0 hrq
      · simp only [φ, Function.update_of_ne hij]; exact hu.1.2 i
    · intro u hu v hv huv
      funext i
      have := congrFun huv i
      by_cases hij : i = j
      · subst hij; simpa [φ] using this
      · simpa [φ, hij] using this
  have hF : (Tc.filter (fun u => φ u ∉ ball k R)).card ≤ (2*R+1)^(k-1) := by
    let E := Fintype.piFinset (Function.update (fun _ : Fin k => Finset.Icc (-(R:ℤ)) R) j {0})
    have hE : E.card = (2*R+1)^(k-1) := by
      simp only [E, Fintype.card_piFinset]
      rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ j)]
      have : ∀ i ∈ Finset.univ \ {j},
          (Function.update (fun _ : Fin k => Finset.Icc (-(R:ℤ)) R) j {0} i).card = 2*R+1 := by
        intro i hi
        have hi' : i ≠ j := by simpa using hi
        simp only [Function.update_of_ne hi', Int.card_Icc]
        omega
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      simp only [Function.update_self, Finset.card_singleton, mul_one]
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [← hE]
    have key : ∀ u ∈ Tc.filter (fun u => φ u ∉ ball k R),
        ∀ v ∈ Tc.filter (fun u => φ u ∉ ball k R),
        (∀ i, i ≠ j → u i = v i) → u j < v j → False := by
      intro u hu v hv hoff hlt
      simp only [Finset.mem_filter, hTc] at hu hv
      apply hu.2
      have hu' := mem_ball.1 hu.1.1
      have hv' := mem_ball.1 hv.1.1
      have hmod : (q:ℤ) ∣ v j - u j := by
        have h1 := hu.1.2 j
        have h2 := hv.1.2 j
        have : u j ≡ v j [ZMOD q] := by unfold Int.ModEq; rw [h1, h2]
        exact Int.ModEq.dvd this
      have hge : u j + q ≤ v j := by
        obtain ⟨m, hm⟩ := hmod
        have : 0 < m := by
          by_contra hm0
          push Not at hm0
          nlinarith
        nlinarith
      rw [mem_ball]
      constructor
      · intro i
        by_cases hij : i = j
        · subst hij; simp only [φ, Function.update_self]
          constructor <;> linarith [(hu'.1 i).1, (hv'.1 i).2]
        · simp only [φ, Function.update_of_ne hij]; exact hu'.1 i
      · have e1 : ∑ i ∈ Finset.univ \ {j}, (φ u i)^2 = ∑ i ∈ Finset.univ \ {j}, (u i)^2 :=
          rest_eq _ _ j (fun i hi => by simp [φ, hi])
        have e2 := rest_eq v u j (fun i hi => (hoff i hi).symm)
        have su := sum_split u j
        have sv := sum_split v j
        have hφj : φ u j = u j + d := by simp [φ]
        rw [sum_split (φ u) j, e1, hφj]
        have : (u j + d)^2 ≤ u j^2 ∨ (u j + d)^2 ≤ v j^2 := by
          rcases le_total 0 (u j + d) with h | h
          · right; nlinarith
          · left; nlinarith
        rcases this with h | h <;> linarith [hu'.2, hv'.2]
    apply Finset.card_le_card_of_injOn (fun u => Function.update u j 0)
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu
      simp only [E, Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Function.update_of_ne hij, Finset.mem_Icc]
        exact (mem_ball.1 (Finset.mem_filter.1 hu.1).1).1 i
    · intro u hu v hv huv
      have hoff : ∀ i, i ≠ j → u i = v i := fun i hi => by
        have := congrFun huv i; simpa [hi] using this
      rcases lt_trichotomy (u j) (v j) with h | h | h
      · exact (key u hu v hv hoff h).elim
      · funext i
        by_cases hij : i = j
        · subst hij; exact h
        · exact hoff i hij
      · exact (key v hv u hu (fun i hi => (hoff i hi).symm) h).elim
  have : cnt k R q c = Tc.card := rfl
  omega

lemma chain (k R q : ℕ) (hq : 0 < q) (c c' : Fin k → ℤ) (hc : ∀ i, 0 ≤ c i ∧ c i < q)
    (hc' : ∀ i, 0 ≤ c' i ∧ c' i < q) (s : Finset (Fin k)) :
    cnt k R q c ≤ cnt k R q (fun i => if i ∈ s then c' i else c i) + s.card * (2*R+1)^(k-1) ∧
    cnt k R q (fun i => if i ∈ s then c' i else c i) ≤ cnt k R q c + s.card * (2*R+1)^(k-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have e1 : (fun i => if i ∈ insert a s then c' i else c i) =
        Function.update (fun i => if i ∈ s then c' i else c i) a (c' a) := by
      funext i
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    have e2 : (fun i => if i ∈ s then c' i else c i) =
        Function.update (fun i => if i ∈ insert a s then c' i else c i) a (c a) := by
      funext i
      by_cases h : i = a
      · subst h; simp [ha]
      · simp [h]
    have s1 := step k R q hq (fun i => if i ∈ s then c' i else c i) a (c' a) (hc' a).1 (hc' a).2
    have s2 := step k R q hq (fun i => if i ∈ insert a s then c' i else c i) a (c a)
      (hc a).1 (hc a).2
    rw [← e1] at s1
    rw [← e2] at s2
    rw [Finset.card_insert_of_notMem ha, add_mul, one_mul]
    omega

lemma diff (k R q : ℕ) (hq : 0 < q) (c c' : Fin k → ℤ) (hc : ∀ i, 0 ≤ c i ∧ c i < q)
    (hc' : ∀ i, 0 ≤ c' i ∧ c' i < q) :
    (cnt k R q c : ℤ) - cnt k R q c' ≤ k * ((q:ℤ) - 1) * (2*(R:ℤ)+1)^(k-1) := by
  have h := (chain k R q hq c c' hc hc' Finset.univ).1
  simp only [Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin] at h
  rcases (by omega : q = 1 ∨ 2 ≤ q) with h1 | h2
  · subst h1
    have : c = c' := by
      funext i; have := hc i; have := hc' i; push_cast at *; omega
    subst this; simp
  · have hB : (0:ℤ) ≤ (2*(R:ℤ)+1)^(k-1) := by positivity
    have hq2 : (2:ℤ) ≤ q := by exact_mod_cast h2
    have hk : (0:ℤ) ≤ k := by positivity
    have h' : (cnt k R q c : ℤ) ≤ cnt k R q c' + k * (2*(R:ℤ)+1)^(k-1) := by exact_mod_cast h
    nlinarith [mul_nonneg hk hB]

lemma key_sum {C : Type*} [Fintype C] (N : C → ℤ) (M : ℤ) (hN : ∀ c c', N c - N c' ≤ M)
    (G : Finset C) :
    |(Fintype.card C : ℤ) * ∑ c ∈ G, N c - G.card * ∑ c, N c| ≤ G.card * Fintype.card C * M := by
  have e : (Fintype.card C : ℤ) * ∑ c ∈ G, N c - G.card * ∑ c, N c =
      ∑ c ∈ G, ∑ c', (N c - N c') := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
  rw [e]
  calc |∑ c ∈ G, ∑ c', (N c - N c')| ≤ ∑ c ∈ G, ∑ c' : C, M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
        rw [abs_le]; constructor <;> linarith [hN c c', hN c' c]
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma not_sum_two_sq (n p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (hmod : n % p ^ 2 = p) :
    ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro h
  have hp2 := hp.two_le
  have hlt : p < p ^ 2 := by nlinarith
  have hn : n = p * (p * (n / p ^ 2) + 1) := by
    have := Nat.div_add_mod n (p ^ 2)
    rw [hmod] at this
    calc n = p ^ 2 * (n / p ^ 2) + p := this.symm
      _ = _ := by ring
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at hmod; simp at hmod; omega
  have hndvd : ¬ p ∣ p * (n / p ^ 2) + 1 := by
    intro hd
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hmem : p ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hp, ⟨_, hn⟩, hn0⟩
  have := h p hmem h3
  have hF : Fact p.Prime := Fact.mk hp
  rw [hn, padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd hndvd] at this
  simp at this

theorem valueGaps : ValueGaps := by
  intro L B
  have hinf : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 4]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num)
  let e := Set.Infinite.natEmbedding _ hinf
  let p : ℕ → ℕ := fun i => (e i).1
  have hpP : ∀ i, (p i).Prime := fun i => (e i).2.1
  have hp3 : ∀ i, p i % 4 = 3 := fun i => (e i).2.2
  have hpinj : ∀ i j, p i = p j → i = j := fun i j h => e.injective (Subtype.ext h)
  let s : ℕ → ℕ := fun i => p i ^ 2
  let a : ℕ → ℕ := fun i => p i + p i ^ 2 * i - i
  have hs : ∀ i ∈ Finset.range L, s i ≠ 0 := fun i _ => pow_ne_zero _ (hpP i).ne_zero
  have pp : Set.Pairwise (Finset.range L : Set ℕ) (fun i j => Nat.Coprime (s i) (s j)) := by
    intro i _ j _ hij
    simp only [s]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hpP i) (hpP j)).mpr (fun h => hij (hpinj _ _ h)))
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s (Finset.range L) hs pp
  refine ⟨k + B * ∏ i ∈ Finset.range L, s i, ?_, ?_⟩
  · have : 0 < ∏ i ∈ Finset.range L, s i :=
      Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hs i hi))
    nlinarith
  · intro i x y hxy
    have hi : i.val ∈ Finset.range L := Finset.mem_range.mpr i.2
    have hk' := hk i.val hi
    set n := k + B * ∏ i ∈ Finset.range L, s i + i.val with hn
    have hdvd : s i.val ∣ ∏ i ∈ Finset.range L, s i := Finset.dvd_prod_of_mem s hi
    have hmod : n % p i.val ^ 2 = p i.val := by
      have h1 : n ≡ a i.val + i.val [MOD s i.val] := by
        rw [hn]
        have : k + B * ∏ i ∈ Finset.range L, s i ≡ k [MOD s i.val] := by
          rw [Nat.ModEq]
          obtain ⟨c, hc⟩ := hdvd
          rw [hc, mul_comm B, mul_assoc, Nat.add_mul_mod_self_left]
        exact Nat.ModEq.add_right _ (this.trans hk')
      have h2 : a i.val + i.val = p i.val + p i.val ^ 2 * i.val := by
        simp only [a]
        have : i.val ≤ p i.val ^ 2 * i.val :=
          Nat.le_mul_of_pos_left _ (pow_pos (hpP _).pos _)
        omega
      rw [h2] at h1
      rw [h1]
      have hp2 := (hpP i.val).two_le
      have hlt : p i.val < p i.val ^ 2 := by nlinarith
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    apply not_sum_two_sq n (p i.val) (hpP _) (hp3 _) hmod
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : (n : ℤ) = x ^ 2 + y ^ 2 := by rw [hn]; push_cast at hxy ⊢; linarith
    zify
    rw [sq_abs, sq_abs]; exact this

theorem localBound : LocalBound := by
  unfold LocalBound
  intro k R q hk hq P S
  intro good ν T
  classical
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  let hat : (Fin k → Fin q) → (Fin k → ℤ) := fun c j => ((c j : ℕ) : ℤ)
  have hhat : ∀ c i, 0 ≤ hat c i ∧ hat c i < q := fun c i => by
    simp only [hat]; exact ⟨by positivity, by exact_mod_cast (c i).isLt⟩
  let cls : (Fin k → ℤ) → (Fin k → Fin q) := fun u j =>
    ⟨(u j % q).toNat, by
      have := Int.emod_lt_of_pos (u j) hq'
      have := Int.emod_nonneg (u j) hq'.ne'
      omega⟩
  have hclsv : ∀ u j, (((cls u j : ℕ)) : ℤ) = u j % q := fun u j => by
    simp only [cls]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hcls : ∀ u c, cls u = c ↔ ∀ j, u j % q = hat c j := by
    intro u c
    constructor
    · rintro rfl j; simp only [hat]; rw [hclsv]
    · intro h; funext j; apply Fin.ext
      have := hclsv u j
      rw [h j] at this
      simp only [hat] at this
      exact_mod_cast this
  let G := Finset.univ.filter (fun v : Fin k → Fin q =>
      ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)
  have hν : ν = G.card := rfl
  have hgood : ∀ u, good u ↔ cls u ∈ G := by
    intro u
    have hev : MvPolynomial.eval (fun j => ((cls u j : ℕ) : ℤ)) P % q =
        MvPolynomial.eval u P % q := by
      have := eval_modEq P q (fun j => ((cls u j : ℕ) : ℤ)) u
        (fun j => by rw [hclsv]; exact Int.mod_modEq _ _)
      exact this
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, good]
    rw [hev]
  let N : (Fin k → Fin q) → ℤ := fun c => (cnt k R q (hat c) : ℤ)
  have hT : (T.card : ℤ) = ∑ c, N c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    push_cast
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [N, cnt]
    congr 2
    exact Finset.filter_congr (fun u _ => hcls u c)
  have hX : ((T.filter good).card : ℤ) = ∑ c ∈ G, N c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := G)
      (fun u hu => (hgood u).1 (Finset.mem_filter.1 hu).2)]
    push_cast
    refine Finset.sum_congr rfl (fun c hc => ?_)
    simp only [N, cnt]
    congr 2
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun u _ => by
      rw [hgood, ← hcls]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩)
  have hN : ∀ c c', N c - N c' ≤ k * ((q:ℤ) - 1) * (2*(R:ℤ)+1)^(k-1) :=
    fun c c' => diff k R q hq (hat c) (hat c') (hhat c) (hhat c')
  have hC : Fintype.card (Fin k → Fin q) = q ^ k := by simp
  have k1 := key_sum N _ hN G
  have k2 := key_sum N _ hN Gᶜ
  rw [hC] at k1 k2
  rw [Finset.card_compl, hC] at k2
  have hsc := Finset.sum_compl_add_sum G N
  have hGle : G.card ≤ q ^ k := by rw [← hC]; exact Finset.card_le_univ G
  rw [hX, hT, hν]
  push_cast [Nat.cast_sub hGle] at k1 k2 ⊢
  have hM : (0:ℤ) ≤ k * ((q:ℤ) - 1) * (2*(R:ℤ)+1)^(k-1) := by
    have : (1:ℤ) ≤ q := by exact_mod_cast hq
    have : (0:ℤ) ≤ (2*(R:ℤ)+1)^(k-1) := by positivity
    have : (0:ℤ) ≤ (q:ℤ) - 1 := by linarith
    positivity
  rcases min_choice (G.card : ℤ) ((q:ℤ) ^ k - G.card) with hm | hm
  · rw [hm]
    calc _ ≤ _ := k1
      _ = _ := by ring
  · rw [hm]
    have e : ∑ c ∈ Gᶜ, N c = ∑ c, N c - ∑ c ∈ G, N c := by linarith
    rw [e] at k2
    calc _ = |(q:ℤ) ^ k * (∑ c, N c - ∑ c ∈ G, N c) - ((q:ℤ) ^ k - G.card) * ∑ c, N c| := by
          rw [← abs_neg]; ring_nf
      _ ≤ _ := k2
      _ = _ := by ring

end OMA.S_mo_259626

theorem OMA.solution : type_of% @OMA.S_mo_259626.main :=
  ⟨OMA.S_mo_259626.localBound, OMA.S_mo_259626.valueGaps⟩
