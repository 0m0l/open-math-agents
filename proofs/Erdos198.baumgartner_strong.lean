import FormalConjectures.ErdosProblems.«198»

open Finset

namespace B198

private structure Pat where
  n : ℕ
  start : Fin n → ℚ
  step : Fin n → ℚ
  nz : ∃ i, step i ≠ 0

private def cut (k : ℕ) (T : ℚ) : ℚ := 2 * ((k : ℚ) + 1) * T
private def smp (p : Pat) (m : ℕ) (i : Fin p.n) : ℚ := p.start i + (m : ℚ) * p.step i

private structure Stg (k : ℕ) (p : Pat) where
  T : ℚ
  tm : ℕ
  fst : Fin p.n
  pos : 0 < T
  bs : ∀ i, |p.start i| ≤ T
  ls : ∀ i, p.step i ≠ 0 → cut k T < |smp p tm i|
  fs : p.step fst ≠ 0
  es : ∀ i < fst, p.step i = 0

private def rad {k : ℕ} {p : Pat} (s : Stg k p) : ℚ := ∑ i, (smp p s.tm i) ^ 2
private def sqS {ι : Type*} (f : ι →₀ ℚ) : ℚ := f.sum fun _ a => a ^ 2
private def InL {ι : Type*} [LinearOrder ι] (k : ℕ) (T R c : ℚ) (f : ι →₀ ℚ) : Prop :=
  sqS f = R ∧ (∀ i, |f i| ≤ T ∨ cut k T < |f i|) ∧ ∃ j, cut k T < |f j| ∧ f j = c ∧ ∀ i < j, |f i| ≤ T

private lemma stg_above (k : ℕ) (p : Pat) (B : ℚ) : ∃ s : Stg k p, B ≤ s.T := by
  classical
  let T : ℚ := max B 1 + ∑ i, |p.start i|
  have hS : 0 ≤ ∑ i, |p.start i| := sum_nonneg fun _ _ => abs_nonneg _
  have hT : 0 < T := by have : (1 : ℚ) ≤ max B 1 := le_max_right _ _; dsimp [T]; linarith
  have hB (i : Fin p.n) : |p.start i| ≤ T :=
    (single_le_sum (f := fun j => |p.start j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left ((zero_le_one : (0 : ℚ) ≤ 1).trans (le_max_right _ _)))
  have hC : 0 ≤ cut k T := by unfold cut; positivity
  let bnd (i : Fin p.n) : ℚ := (cut k T + |p.start i|) / |p.step i|
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, bnd i)
  let sup := univ.filter fun i : Fin p.n => p.step i ≠ 0
  have hs : sup.Nonempty := let ⟨i, hi⟩ := p.nz; ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine ⟨⟨T, m, sup.min' hs, hT, hB, fun i hi => ?_, (mem_filter.mp (min'_mem sup hs)).2,
    fun i hi => by_contra fun hn => not_lt_of_ge (min'_le sup i (mem_filter.mpr ⟨mem_univ _, hn⟩)) hi⟩,
    (le_max_left B 1).trans (le_add_of_nonneg_right hS)⟩
  have hb := (div_lt_iff₀ (abs_pos.mpr hi)).mp <|
    (single_le_sum (f := bnd) (fun _ _ => div_nonneg (add_nonneg hC (abs_nonneg _)) (abs_nonneg _)) (mem_univ i)).trans_lt hm
  have htr := abs_sub (smp p m i) (p.start i)
  rw [show smp p m i - p.start i = (m : ℚ) * p.step i by unfold smp; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at htr
  linarith

private lemma growing (k : ℕ) : ∃ e : ℕ → Pat, Function.Surjective e ∧
    ∃ s : ∀ n, Stg k (e n), ∀ m n, m < n → rad (s m) + 1 ≤ (s n).T := by
  classical
  haveI : Countable Pat := Function.Injective.countable (f := fun p : Pat => (⟨p.n, p.start, p.step⟩ : Σ n, (Fin n → ℚ) × (Fin n → ℚ)))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
  haveI : Nonempty Pat := ⟨⟨1, fun _ => 0, fun _ => 1, ⟨0, one_ne_zero⟩⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Pat
  let cs (n : ℕ) (B : ℚ) := (stg_above k (e n) B).choose
  let B : ℕ → ℚ := Nat.rec 0 fun n b => max b (rad (cs n b) + 1)
  have hM : Monotone B := monotone_nat_of_le_succ fun n => le_max_left _ _
  exact ⟨e, he, fun n => cs n (B n), fun m n hmn =>
    ((le_max_right (B m) (rad (cs m (B m)) + 1)).trans (hM hmn)).trans (stg_above k (e n) (B n)).choose_spec⟩

private lemma capture {ι : Type*} [LinearOrder ι] {k : ℕ} (e : ℕ → Pat) (he : Function.Surjective e)
    (s : ∀ n, Stg k (e n)) (x y : ι →₀ ℚ) (hy : y ≠ 0) :
    ∃ n m : ℕ, InL k (s n).T (rad (s n)) (smp (e n) (s n).tm (s n).fst) (x + m • y) := by
  let U := x.support ∪ y.support; let q := U.orderIsoOfFin rfl
  let p : Pat := ⟨U.card, fun i => x (q i).1, fun i => y (q i).1, by
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy
    exact ⟨q.symm ⟨j, mem_union_right _ hj⟩, by simpa using Finsupp.mem_support_iff.mp hj⟩⟩
  obtain ⟨n, hn⟩ := he p
  refine ⟨n, (s n).tm, ?_⟩
  suffices ∀ (p' : Pat), p' = p → ∀ (st : Stg k p'), InL k st.T (rad st) (smp p' st.tm st.fst) (x + st.tm • y) from this (e n) hn (s n)
  rintro _ rfl st
  let f := x + st.tm • y
  have hoff (j : ι) (hj : j ∉ U) : f j = 0 := by
    have : x j = 0 ∧ y j = 0 := by simpa [U, Finsupp.mem_support_iff, not_or] using hj
    simp [f, this]
  have hc (i : Fin p.n) : f (q i).1 = smp p st.tm i := by simp [f, p, smp]
  have hsm (i : Fin p.n) (hi : p.step i = 0) : |f (q i).1| ≤ st.T := by rw [hc, smp, hi, mul_zero, add_zero]; exact st.bs i
  have hlg (i : Fin p.n) (hi : p.step i ≠ 0) : cut k st.T < |f (q i).1| := by rw [hc]; exact st.ls i hi
  have hsup : f.support ⊆ U := fun j hj => by_contra fun h => Finsupp.mem_support_iff.mp hj (hoff j h)
  refine ⟨?_, fun j => ?_, (q st.fst).1, hlg _ st.fs, hc _, fun j hj => ?_⟩
  · rw [sqS, Finsupp.sum_of_support_subset f hsup _ (fun _ _ => by simp), rad]
    exact (sum_bij (fun i _ => (q i).1) (fun i _ => (q i).2) (fun _ _ _ _ h => q.injective (Subtype.ext h))
      (fun j hj => ⟨q.symm ⟨j, hj⟩, mem_univ _, by simp⟩) fun i _ => by rw [hc]).symm
  · by_cases hj : j ∈ U
    · let i := q.symm ⟨j, hj⟩; have hi : (q i).1 = j := by simp [i]
      rw [← hi]; exact (em (p.step i = 0)).imp (hsm i) (hlg i)
    · rw [hoff j hj, abs_zero]; exact Or.inl st.pos.le
  · by_cases hjU : j ∈ U
    · let i := q.symm ⟨j, hjU⟩; have hi : (q i).1 = j := by simp [i]
      have hlt : q i < q st.fst := show (q i).1 < (q st.fst).1 by rwa [hi]
      change |f j| ≤ st.T; rw [← hi]; exact hsm i (st.es i (q.lt_iff_lt.mp hlt))
    · rw [hoff j hjU, abs_zero]; exact st.pos.le

private lemma one_lg (k : ℕ) {T x y z a b c : ℚ} (hT : 0 < T) (hx : cut k T < |x|) (hy : |y| ≤ T) (hz : |z| ≤ T)
    (ha : 1 ≤ |a|) (hb : |b| ≤ k) (hc : |c| ≤ k) (hrel : a * x + b * y + c * z = 0) : False := by
  have h1 : |x| ≤ |a * x| := by rw [abs_mul, ← one_mul |x|]; simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  have h2 : |b * y| ≤ (k : ℚ) * T := by rw [abs_mul]; exact mul_le_mul hb hy (abs_nonneg _) (Nat.cast_nonneg _)
  have h3 : |c * z| ≤ (k : ℚ) * T := by rw [abs_mul]; exact mul_le_mul hc hz (abs_nonneg _) (Nat.cast_nonneg _)
  have h4 : |a * x| ≤ |b * y| + |c * z| := by rw [show a * x = -(b * y + c * z) by linarith, abs_neg]; exact abs_add_le _ _
  unfold cut at hx; linarith

private lemma ord_conf {ι : Type*} [LinearOrder ι] (k : ℕ) (T R M : ℕ → ℚ) (hT : ∀ n, 0 < T n)
    (hp : ∀ m n, m < n → ∀ f : ι →₀ ℚ, InL k (T m) (R m) (M m) f → ∀ i, |f i| ≤ T n)
    {x y z : ι →₀ ℚ} {nx ny nz : ℕ} (hx : InL k (T nx) (R nx) (M nx) x)
    (hy : InL k (T ny) (R ny) (M ny) y) (hz : InL k (T nz) (R nz) (M nz) z)
    {a b c : ℚ} (habc : a + b + c = 0) (ha : 1 ≤ |a| ∧ |a| ≤ k) (hb : 1 ≤ |b| ∧ |b| ≤ k)
    (hc : 1 ≤ |c| ∧ |c| ≤ k) (hrel : ∀ i, a * x i + b * y i + c * z i = 0) (hyz : ny ≤ nz) (hxz : nx < nz) : False := by
  obtain ⟨jz, hzhi, hzm, hze⟩ := hz.2.2
  rcases lt_or_eq_of_le hyz with hyz | rfl
  · exact one_lg k (hT nz) hzhi (hp nx nz hxz x hx jz) (hp ny nz hyz y hy jz) hc.1 ha.2 hb.2 (by linarith [hrel jz])
  obtain ⟨jy, hyhi, hym, hye⟩ := hy.2.2
  rcases lt_trichotomy jy jz with hj | rfl | hj
  · exact one_lg k (hT ny) hyhi (hp nx ny hxz x hx jy) (hze jy hj) hb.1 ha.2 hc.2 (by linarith [hrel jy])
  · have ha0 : a ≠ 0 := fun h => by have := ha.1; norm_num [h] at this
    have hm : x jy = M ny := sub_eq_zero.mp <| (mul_eq_zero.mp (by have := hrel jy; rw [hym, hzm] at this; linear_combination this - M ny * habc : a * (x jy - M ny) = 0)).resolve_left ha0
    have hlow := hp nx ny hxz x hx jy; rw [hm] at hlow; rw [hym] at hyhi
    have : T ny ≤ cut k (T ny) := by unfold cut; nlinarith [hT ny, Nat.cast_nonneg (α := ℚ) k]
    linarith
  · exact one_lg k (hT ny) hzhi (hp nx ny hxz x hx jz) (hye jz hj) hc.1 ha.2 hb.2 (by linarith [hrel jz])

private lemma same_rad {ι : Type*} (x y z : ι →₀ ℚ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hxy : sqS x = sqS y) (hxz : sqS x = sqS z) (hrel : ∀ i, a * x i + b * y i = (a + b) * z i) : x = y := by
  classical
  let U := x.support ∪ y.support ∪ z.support
  have hxU : x.support ⊆ U := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hyU : y.support ⊆ U := fun _ h => mem_union_left _ (mem_union_right _ h)
  have hzU : z.support ⊆ U := fun _ h => mem_union_right _ h
  have he (f : ι →₀ ℚ) (hf : f.support ⊆ U) : sqS f = ∑ i ∈ U, (f i) ^ 2 :=
    sum_subset hf fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]
  have hid (i : ι) : a * b * (x i - y i) ^ 2 = (a + b) * (a * (x i) ^ 2 + b * (y i) ^ 2) - (a + b) ^ 2 * (z i) ^ 2 := by
    linear_combination -(congrArg (· ^ 2) (hrel i))
  have hs : ∑ i ∈ U, (x i - y i) ^ 2 = 0 := (mul_eq_zero.mp <| by
    rw [mul_sum]; simp_rw [hid]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← he x hxU, ← he y hyU, ← he z hzU, ← hxy, ← hxz]; ring).resolve_left (mul_pos ha hb).ne'
  ext i; by_cases hi : i ∈ U
  · have hle := single_le_sum (f := fun j => (x j - y j) ^ 2) (fun _ _ => sq_nonneg _) hi
    rw [hs] at hle; nlinarith [sq_nonneg (x i - y i)]
  · rw [Finsupp.notMem_support_iff.mp fun h => hi (hxU h), Finsupp.notMem_support_iff.mp fun h => hi (hyU h)]

private lemma triple {ι : Type*} [LinearOrder ι] (k : ℕ) (T R C : ℕ → ℚ) (hT : ∀ n, 0 < T n)
    (hpr : ∀ m n, m < n → R m + 1 ≤ T n) (x d : ι →₀ ℚ) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l < k)
    {ni nj nl : ℕ} (hi : InL k (T ni) (R ni) (C ni) (x + i • d)) (hj : InL k (T nj) (R nj) (C nj) (x + j • d))
    (hk : InL k (T nl) (R nl) (C nl) (x + l • d)) : x + i • d = x + l • d := by
  let a : ℚ := (l : ℚ) - j; let b : ℚ := (j : ℚ) - i; let c : ℚ := a + b
  have hab : 1 ≤ a ∧ 1 ≤ b := ⟨by dsimp [a]; have : (j : ℚ) + 1 ≤ l := (by exact_mod_cast hjl); linarith,
    by dsimp [b]; have : (i : ℚ) + 1 ≤ j := (by exact_mod_cast hij); linarith⟩
  have hc : c ≤ k := by dsimp [c, a, b]; have : (l : ℚ) ≤ k := (by exact_mod_cast hl.le); linarith [Nat.cast_nonneg (α := ℚ) i]
  have hpa : 0 < a := lt_of_lt_of_le zero_lt_one hab.1
  have hpb : 0 < b := lt_of_lt_of_le zero_lt_one hab.2
  have hpc : 0 < c := add_pos hpa hpb
  have hrel (u : ι) : a * (x + i • d) u + b * (x + l • d) u = c * (x + j • d) u := by
    simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]; dsimp [a, b, c]; ring
  by_cases heq : ni = nl ∧ nl = nj
  · exact same_rad _ _ _ hpa hpb (by rw [hi.1, hk.1, heq.1]) (by rw [hi.1, hj.1, heq.1, heq.2]) hrel
  · exfalso
    have hp (m n : ℕ) (hmn : m < n) (f : ι →₀ ℚ) (hf : InL k (T m) (R m) (C m) f) (u : ι) : |f u| ≤ T n := by
      classical
      have h0 : 0 ≤ sqS f := sum_nonneg fun _ _ => sq_nonneg _
      have h1 : |f u| ≤ sqS f + 1 := by
        by_cases hz : f u = 0; · simp [hz]; linarith
        have : (f u) ^ 2 ≤ sqS f := single_le_sum (f := fun v => (f v) ^ 2) (fun _ _ => sq_nonneg _) (Finsupp.mem_support_iff.mpr hz)
        nlinarith [sq_nonneg (|f u| - 1 / 2), sq_abs (f u)]
      rw [hf.1] at h1; exact h1.trans (hpr m n hmn)
    have ha : 1 ≤ |a| ∧ |a| ≤ k := by rw [abs_of_pos hpa]; exact ⟨hab.1, by dsimp [c] at hc; linarith⟩
    have hb : 1 ≤ |b| ∧ |b| ≤ k := by rw [abs_of_pos hpb]; exact ⟨hab.2, by dsimp [c] at hc; linarith⟩
    have hcn : 1 ≤ |-c| ∧ |-c| ≤ k := by rw [abs_neg, abs_of_pos hpc]; exact ⟨by dsimp [c]; linarith, hc⟩
    have hrl : ∀ u, a * (x + i • d) u + b * (x + l • d) u + (-c) * (x + j • d) u = 0 := fun u => by linarith [hrel u]
    have habc : a + b + (-c) = 0 := by dsimp [c]; ring
    rcases le_total ni nl with h1 | h1
    · rcases le_total nl nj with h2 | h2
      · exact ord_conf k T R C hT hp hi hk hj habc ha hb hcn hrl h2 (by omega)
      · rcases le_total ni nj with h3 | h3
        · exact ord_conf k T R C hT hp hi hj hk (by linarith) ha hcn hb (fun u => by linarith [hrl u]) h2 (by omega)
        · exact ord_conf k T R C hT hp hj hi hk (by linarith) hcn ha hb (fun u => by linarith [hrl u]) h1 (by omega)
    · rcases le_total ni nj with h3 | h3
      · exact ord_conf k T R C hT hp hk hi hj (by linarith) hb ha hcn (fun u => by linarith [hrl u]) h3 (by omega)
      · rcases le_total nl nj with h2 | h2
        · exact ord_conf k T R C hT hp hk hj hi (by linarith) hb hcn ha (fun u => by linarith [hrl u]) h3 (by omega)
        · exact ord_conf k T R C hT hp hj hk hi (by linarith) hcn hb ha (fun u => by linarith [hrl u]) h1 (by omega)

end B198

open B198 in
theorem OMA.solution : type_of% @Erdos198.baumgartner_strong := by
  classical
  intro V _ _ k
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let eV : V ≃ₗ[ℚ] (ι →₀ ℚ) := (Module.Basis.ofVectorSpace ℚ V).repr
  obtain ⟨e, he, s, hs⟩ := growing k
  let T n := (s n).T; let R n := rad (s n); let C n := smp (e n) (s n).tm (s n).fst
  let X : Set V := {x | ∃ n, InL k (T n) (R n) (C n) (eV x)}
  refine ⟨X, fun Y ⟨a, d, hY⟩ => ?_, fun Y ⟨a, d, hY⟩ => ?_⟩
  · have hd : d ≠ 0 := fun h => by
      have hy : Y = {a} := by rw [hY.eq, h]; ext b; exact ⟨fun ⟨_, _, e⟩ => by simpa using e.symm, fun hb => ⟨0, by simp, by simpa using hb.symm⟩⟩
      have := hY.card; change Y.encard = ⊤ at this; simp [hy] at this
    obtain ⟨n, m, hm⟩ := capture e he s (eV a) (eV d) fun h => hd (eV.injective (h.trans eV.map_zero.symm))
    exact ⟨a + m • d, ⟨n, by simpa only [map_add, map_nsmul] using hm⟩, hY.eq ▸ ⟨m, by simp, rfl⟩⟩
  · by_contra! hbad
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := (Set.two_lt_ncard_iff ((Set.finite_of_encard_eq_coe hY.card).subset Set.inter_subset_right)).mp hbad
    let f (n : ℕ) := a + n • d
    have hn (x : V) (hx : x ∈ Y) : ∃ i < k, x = f i := let ⟨i, hi, e⟩ := hY.eq ▸ hx; ⟨i, ENat.coe_lt_coe.mp hi, e.symm⟩
    have ho {i j l} (h1 : i < j) (h2 : j < l) (h3 : l < k) (hi : f i ∈ X) (hj : f j ∈ X) (hl : f l ∈ X) : f i = f l := by
      obtain ⟨ni, hni⟩ := hi; obtain ⟨nj, hnj⟩ := hj; obtain ⟨nl, hnl⟩ := hl
      apply eV.injective; simp only [f, map_add, map_nsmul] at hni hnj hnl ⊢
      exact triple k T R C (fun n => (s n).pos) hs (eV a) (eV d) h1 h2 h3 hni hnj hnl
    obtain ⟨i, hi, rfl⟩ := hn u hu.2; obtain ⟨j, hj, rfl⟩ := hn v hv.2; obtain ⟨l, hl, rfl⟩ := hn w hw.2
    rcases lt_or_gt_of_ne (fun h => huv (congrArg f h)) with h1 | h1
    · rcases lt_or_gt_of_ne (fun h => hvw (congrArg f h)) with h2 | h2
      · exact huw (ho h1 h2 hl hu.1 hv.1 hw.1)
      · rcases lt_or_gt_of_ne (fun h => huw (congrArg f h)) with h3 | h3
        · exact huv (ho h3 h2 hj hu.1 hw.1 hv.1)
        · exact hvw (ho h3 h1 hj hw.1 hu.1 hv.1).symm
    · rcases lt_or_gt_of_ne (fun h => huw (congrArg f h)) with h2 | h2
      · exact hvw (ho h1 h2 hl hv.1 hu.1 hw.1)
      · rcases lt_or_gt_of_ne (fun h => hvw (congrArg f h)) with h3 | h3
        · exact huv (ho h3 h2 hi hv.1 hw.1 hu.1).symm
        · exact huw (ho h3 h1 hi hw.1 hv.1 hu.1).symm
