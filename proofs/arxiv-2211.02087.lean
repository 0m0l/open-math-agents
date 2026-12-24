import OMAStatements.S_arxiv_2211_02087

open OMA.S_arxiv_2211_02087 Polynomial

namespace OMA.P_arxiv_2211_02087

lemma prod_lift {K L : Type} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (s : Multiset L) (c : L) (n : ℕ)
    (h : ∀ t ∈ s, ∃ y ∈ E, y ^ n = c * t) :
    ∃ y ∈ E, y ^ n = c ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, E.one_mem, by simp⟩
  | cons t s ih =>
    obtain ⟨a, ha, ha'⟩ := h t (by simp)
    obtain ⟨b, hb, hb'⟩ := ih (fun u hu => h u (by simp [hu]))
    refine ⟨a * b, E.mul_mem ha hb, ?_⟩
    rw [mul_pow, ha', hb', Multiset.card_cons, Multiset.prod_cons, pow_succ]
    ring

lemma solve {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (F G : L[X]) (m : ℕ) (hm : 0 < m) (hF : F.Monic)
    (hc : ∀ t, F.eval t ≠ 0 ∨ G.eval t ≠ 0)
    (h0 : F.eval 0 = 0) (hd : G.natDegree < F.natDegree)
    (b : Option L) (hb : ¬ ((b = some 0 ∨ b = none) ∧
      projectiveMap F G m ⁻¹' {b} = {b})) :
    ∀ j z, z ^ (m ^ j) = 1 → z ∈ IntermediateField.adjoin K
      (backwardOrbit (projectiveMap F G m) b) := by
  classical
  let φ := projectiveMap F G m
  let S := backwardOrbit φ b
  let E := IntermediateField.adjoin K S
  have g0 : G.eval 0 ≠ 0 := (hc 0).resolve_left (by simp [h0])
  have zeroφ : φ (some 0) = some 0 := by simp [φ, projectiveMap, zero_pow hm.ne', g0, h0]
  have noneφ : φ none = none := by simp [φ, projectiveMap]
  let P := fun x : L => F - C x * G
  have pd (x : L) : (P x).natDegree = F.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le x G).trans_lt hd)
  have pm (x : L) : (P x).Monic :=
    hF.sub_of_left (degree_lt_degree ((natDegree_C_mul_le x G).trans_lt hd))
  have pcard (x : L) : (P x).roots.card = F.natDegree :=
    (IsAlgClosed.splits (P x)).natDegree_eq_card_roots.symm.trans (pd x)
  let c0 : L := -G.eval 0 / (-1)^F.natDegree
  have c0ne : c0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr g0) (pow_ne_zero _ (by simp))
  have pprod (x : L) : (P x).roots.prod = c0 * x := by
    have h := (IsAlgClosed.splits (P x)).coeff_zero_eq_prod_roots_of_monic (pm x)
    rw [pd, coeff_zero_eq_eval_zero] at h
    simp [P, h0] at h
    dsimp only [c0]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero _ (by simp : (-1 : L) ≠ 0))).2
    rw [mul_comm ((P x).roots.prod), ← h]
    ring
  have lift (x t : L) (ht : t ∈ (P x).roots) :
      ∃ y, y ^ m = t ∧ φ (some y) = some x := by
    have er := (mem_roots (pm x).ne_zero).1 ht
    change (P x).eval t = 0 at er
    simp [P, sub_eq_zero] at er
    have gt : G.eval t ≠ 0 := by
      intro g
      exact (hc t).elim (fun f => f (by simp [er, g])) (fun h => h g)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hm
    refine ⟨y, hy, ?_⟩
    simp [φ, projectiveMap, hy, gt, er]
  have back {x y : L} (hx : x ∈ S) (hy : φ (some y) = some x) : y ∈ S := by
    obtain ⟨n, hn, h⟩ := hx
    exact ⟨n+1, by omega, by rw [Function.iterate_succ_apply, hy, h]⟩
  have pre {y : L} (hy : φ (some y) = b) : y ∈ S :=
    ⟨1, by decide, by simpa using hy⟩
  have seed : ∃ a ∈ S, a ≠ 0 := by
    by_cases be : b = some 0 ∨ b = none
    · by_contra! no
      apply hb
      refine ⟨be, ?_⟩
      ext v
      change φ v = b ↔ v = b
      have fix : φ b = b := by rcases be with rfl | rfl <;> assumption
      constructor
      · intro hv
        cases v with
        | none => simpa [noneφ] using hv
        | some x =>
          have hx : x = 0 := no x (pre hv)
          subst x
          simpa [zeroφ] using hv
      · rintro rfl
        exact fix
    · cases b with
      | none => exact False.elim (be (Or.inr rfl))
      | some x =>
        have xne : x ≠ 0 := fun h => be (Or.inl (by simp [h]))
        have root : ∃ t, t ∈ (P x).roots := by
          by_contra! h
          have hh : (P x).roots = 0 := Multiset.eq_zero_of_forall_notMem h
          have := pcard x
          rw [hh] at this
          simp at this
          omega
        obtain ⟨t, ht⟩ := root
        obtain ⟨a, ha, hp⟩ := lift x t ht
        refine ⟨a, pre hp, ?_⟩
        intro h
        subst a
        rw [zeroφ] at hp
        exact xne (Option.some.inj hp).symm
  have sib (a u : L) (ha : a ∈ S) (hu : u ^ m = 1) : a*u ∈ S := by
    obtain ⟨n, hn, he⟩ := ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨k+1, by omega, ?_⟩
    rw [Function.iterate_succ_apply] at he ⊢
    have eq : φ (some (a*u)) = φ (some a) := by simp [φ, projectiveMap, mul_pow, hu]
    rw [eq, he]
  have allLift : ∀ j : ℕ, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ S, ∃ y ∈ E, y^(m^j) = c*x := by
    intro j
    induction j with
    | zero =>
      exact ⟨1, one_ne_zero, fun x hx => ⟨x, IntermediateField.subset_adjoin K S hx, by simp⟩⟩
    | succ j ih =>
      obtain ⟨c, cn, hing⟩ := ih
      refine ⟨(c^m)^F.natDegree * c0, mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ cn)) c0ne, ?_⟩
      intro x hx
      have h : ∀ t ∈ (P x).roots, ∃ y ∈ E, y^(m^(j+1)) = c^m*t := by
        intro t ht
        obtain ⟨a, ha, hp⟩ := lift x t ht
        obtain ⟨y, hy, he⟩ := hing a (back hx hp)
        exact ⟨y, hy, by rw [pow_succ m, pow_mul, he, mul_pow, ha]⟩
      obtain ⟨y, hy, he⟩ := prod_lift E (P x).roots (c^m) (m^(j+1)) h
      exact ⟨y, hy, by rw [he, pcard, pprod, mul_assoc]⟩
  obtain ⟨a, ha, an⟩ := seed
  intro j
  induction j with
  | zero =>
    intro z hz
    have he : z = 1 := by simpa using hz
    rw [he]
    exact E.one_mem
  | succ j ih =>
    intro z hz
    have hu : (z^(m^j))^m = 1 := by rw [← pow_mul, ← pow_succ]; exact hz
    obtain ⟨c, cn, hl⟩ := allLift j
    obtain ⟨v, hv, hv'⟩ := hl a ha
    obtain ⟨w, hw, hw'⟩ := hl (a*z^(m^j)) (sib a _ ha hu)
    have vn : v^(m^j) ≠ 0 := hv' ▸ mul_ne_zero cn an
    have eq : (w/v)^(m^j) = z^(m^j) := by
      rw [div_pow, hw', hv', ← mul_assoc, mul_comm (c*a), mul_div_cancel_right₀ _ (mul_ne_zero cn an)]
    have zn : z^(m^j) ≠ 0 := by intro h; rw [h, zero_pow hm.ne'] at hu; exact zero_ne_one hu
    have hq : (z/(w/v))^(m^j) = 1 := by rw [div_pow, eq, div_self zn]
    have hmemb := E.mul_mem (ih _ hq) (E.div_mem hw hv)
    rw [div_mul_cancel₀ _ (fun h => zn (by rw [← eq, h, zero_pow (pow_ne_zero _ hm.ne')]))] at hmemb
    exact hmemb

end OMA.P_arxiv_2211_02087

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02087.main := by
  intro K _ F G m hm hF hG hc h0 hd hchar b
  apply OMA.P_arxiv_2211_02087.solve _ _ m (by omega) (hF.map _)
  · intro t
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using
      (Polynomial.aeval_ne_zero_of_isCoprime hc t)
  · rw [Polynomial.eval_zero_map, h0, map_zero]
  · simpa using hd
