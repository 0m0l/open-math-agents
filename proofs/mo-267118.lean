import OMAStatements.S_mo_267118

namespace OMA.S_mo_267118
open Filter Topology

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (o : V)

open Classical in
noncomputable def kf : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | n+1, x => (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, kf n y

open Classical in
theorem walkSum_eq (n : ℕ) (x : V) :
    ∑ w ∈ G.finsetWalkLength n x o, (w.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod
      = kf G o n x := by
  induction n generalizing x with
  | zero =>
    unfold SimpleGraph.finsetWalkLength
    by_cases h : x = o
    · subst h; simp [kf]
    · simp [kf, h]
  | succ n ih =>
    unfold SimpleGraph.finsetWalkLength
    rw [Finset.sum_biUnion]
    · simp only [Finset.sum_map]
      rw [kf, Finset.mul_sum]
      symm
      convert (Finset.sum_subtype (p := (· ∈ G.neighborSet x)) (G.neighborFinset x) (by simp)
        (fun i => (↑(G.degree x) : ℝ)⁻¹ * kf G o n i)) with y _
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rfl
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_map] at hw1 hw2
      obtain ⟨p, _, rfl⟩ := hw1
      obtain ⟨q, _, hq⟩ := hw2
      change SimpleGraph.Walk.cons _ q = SimpleGraph.Walk.cons _ p at hq
      injection hq with h0 h1 h2
      exact hab (Subtype.ext h1.symm)

theorem returnProb_eq (n : ℕ) : returnProb G o n = kf G o n o := walkSum_eq G o n o

theorem kf_nonneg (n : ℕ) (x : V) : 0 ≤ kf G o n x := by
  induction n generalizing x with
  | zero => simp only [kf]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [kf]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ih y)

theorem kf_succ (n : ℕ) (x : V) (hx : 0 < G.degree x) :
    (G.degree x : ℝ) * kf G o (n+1) x = ∑ y ∈ G.neighborFinset x, kf G o n y := by
  simp only [kf]
  have : (G.degree x : ℝ) ≠ 0 := by positivity
  field_simp

open Classical in
noncomputable def ball : ℕ → Finset V
  | 0 => {o}
  | r+1 => ball r ∪ (ball r).biUnion fun x => G.neighborFinset x

theorem ball_mono_succ (r : ℕ) : ball G o r ⊆ ball G o (r+1) := by
  classical
  intro x hx; simp only [ball]; exact Finset.mem_union_left _ hx

theorem ball_mono {r s : ℕ} (h : r ≤ s) : ball G o r ⊆ ball G o s := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (ball_mono_succ G o _)

theorem ball_adj {r : ℕ} {x y : V} (hx : x ∈ ball G o r) (h : G.Adj x y) :
    y ∈ ball G o (r+1) := by
  classical
  simp only [ball]
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.2 ⟨x, hx, by simpa using h⟩

theorem kf_supp (n : ℕ) (x : V) (h : kf G o n x ≠ 0) : x ∈ ball G o n := by
  induction n generalizing x with
  | zero =>
    simp only [kf] at h
    split_ifs at h with hx
    · subst hx; simp [ball]
    · exact absurd rfl h
  | succ n ih =>
    simp only [kf] at h
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    exact ball_adj G o (ih y hy0) ((G.mem_neighborFinset x y).1 hy).symm

/-- swapping the double sum over adjacent pairs -/
theorem swap_sum (B : Finset V) (F : V → V → ℝ)
    (hF : ∀ x y, G.Adj x y → F x y ≠ 0 → x ∈ B ∧ y ∈ B) :
    ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, F x y = ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, F y x := by
  classical
  have key : ∀ H : V → V → ℝ, (∀ x y, G.Adj x y → H x y ≠ 0 → y ∈ B) →
      ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, H x y
        = ∑ x ∈ B, ∑ y ∈ B, if G.Adj x y then H x y else 0 := by
    intro H hH
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro y hy
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy.2
    · intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      by_contra hne
      exact hy.2 ⟨hH x y hy.1 hne, hy.1⟩
    · intro _ _; rfl
  rw [key F (fun x y h h' => (hF x y h h').2),
    key (fun x y => F y x) (fun x y h h' => (hF y x h.symm h').1), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  simp only [G.adj_comm]

theorem sum_nbr_const (x : V) (c : ℝ) :
    ∑ _y ∈ G.neighborFinset x, c = (G.degree x : ℝ) * c := by
  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

theorem o_mem_ball (R : ℕ) : o ∈ ball G o R :=
  ball_mono G o (Nat.zero_le R) (by simp [ball])

theorem M_eq (hdeg : ∀ x, 0 < G.degree x) (R : ℕ) (a : ℕ) :
    ∀ b, a + b ≤ R → ∑ x ∈ ball G o R, (G.degree x : ℝ) * kf G o a x * kf G o b x
      = (G.degree o : ℝ) * kf G o (a+b) o := by
  induction a with
  | zero =>
    intro b _
    rw [Finset.sum_eq_single o]
    · simp [kf]
    · intro x _ hx; simp [kf, hx]
    · intro h; exact absurd (o_mem_ball G o R) h
  | succ a ih =>
    intro b hab
    have e1 : ∀ x ∈ ball G o R, (G.degree x : ℝ) * kf G o (a+1) x * kf G o b x
        = ∑ y ∈ G.neighborFinset x, kf G o b x * kf G o a y := by
      intro x _
      rw [kf_succ G o a x (hdeg x), mul_comm, Finset.mul_sum]
    have e2 : ∀ x ∈ ball G o R, ∑ y ∈ G.neighborFinset x, kf G o b y * kf G o a x
        = (G.degree x : ℝ) * kf G o a x * kf G o (b+1) x := by
      intro x _
      rw [← Finset.sum_mul, ← kf_succ G o b x (hdeg x)]; ring
    rw [Finset.sum_congr rfl e1, swap_sum G (ball G o R) _ ?_, Finset.sum_congr rfl e2,
      ih (b+1) (by omega)]
    · congr 2; omega
    · intro x y _ h
      refine ⟨ball_mono G o (by omega) (kf_supp G o b x (left_ne_zero_of_mul h)),
        ball_mono G o (by omega) (kf_supp G o a y (right_ne_zero_of_mul h))⟩

theorem mass_eq (hdeg : ∀ x, 0 < G.degree x) (R : ℕ) (a : ℕ) (ha : a + 1 ≤ R) :
    ∑ x ∈ ball G o R, (G.degree x : ℝ) * kf G o a x = (G.degree o : ℝ) := by
  induction a with
  | zero =>
    rw [Finset.sum_eq_single o]
    · simp [kf]
    · intro x _ hx; simp [kf, hx]
    · intro h; exact absurd (o_mem_ball G o R) h
  | succ a ih =>
    have e1 : ∀ x ∈ ball G o R, (G.degree x : ℝ) * kf G o (a+1) x
        = ∑ y ∈ G.neighborFinset x, kf G o a y := fun x _ => kf_succ G o a x (hdeg x)
    have e2 : ∀ x ∈ ball G o R, ∑ y ∈ G.neighborFinset x, kf G o a x
        = (G.degree x : ℝ) * kf G o a x := fun x _ => sum_nbr_const G x _
    rw [Finset.sum_congr rfl e1, swap_sum G (ball G o R) _ ?_, Finset.sum_congr rfl e2,
      ih (by omega)]
    intro x y hxy h
    have hy := kf_supp G o a y h
    exact ⟨ball_mono G o (by omega) (ball_adj G o hy hxy.symm), ball_mono G o (by omega) hy⟩

omit [G.LocallyFinite] in
theorem walk_tele (φ : V → ℝ) {u v : V} (w : G.Walk u v) :
    φ u - φ v ≤ (w.darts.map fun d => |φ d.fst - φ d.snd|).sum := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    have := le_abs_self (φ a - φ b)
    linarith

theorem darts_le (B : Finset V) (h : V → V → ℝ) (hnn : ∀ x y, 0 ≤ h x y)
    (hB : ∀ x y, G.Adj x y → h x y ≠ 0 → x ∈ B) (l : List G.Dart) (hl : l.Nodup) :
    (l.map fun d => h d.fst d.snd).sum ≤ ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, h x y := by
  classical
  rw [← List.sum_toFinset _ hl, ← Finset.sum_filter_ne_zero]
  let emb : G.Dart ↪ (Σ _ : V, V) := ⟨fun d => ⟨d.fst, d.snd⟩, by
    intro d1 d2 hd
    simp only [Sigma.mk.injEq, heq_eq_eq] at hd
    exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext hd.1 hd.2)⟩
  have e : ∑ d ∈ l.toFinset with h d.fst d.snd ≠ 0, h d.fst d.snd
      = ∑ p ∈ (l.toFinset.filter fun d => h d.fst d.snd ≠ 0).map emb, h p.1 p.2 := by
    rw [Finset.sum_map]; rfl
  rw [e, show (∑ x ∈ B, ∑ y ∈ G.neighborFinset x, h x y)
      = ∑ p ∈ B.sigma (fun x => G.neighborFinset x), h p.1 p.2 from (Finset.sum_sigma B (fun x => G.neighborFinset x) (fun p => h p.1 p.2)).symm]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_map, Finset.mem_filter] at hp
    obtain ⟨d, ⟨_, hd⟩, rfl⟩ := hp
    simp only [Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
    exact ⟨hB _ _ d.adj hd, d.adj⟩
  · intros; exact hnn _ _

theorem nash [Infinite V] (hconn : G.Connected) (f : V → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (A B : Finset V) (hA : ∀ x, f x ≠ 0 → x ∈ A) (hAB : ∀ x ∈ A, x ∈ B)
    (hN : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) :
    (∑ x ∈ B, (G.degree x : ℝ) * f x ^ 2) ^ 3 ≤
      4 * (∑ x ∈ B, (G.degree x : ℝ) * f x) ^ 4 *
        ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
  classical
  set N2 := ∑ x ∈ B, (G.degree x : ℝ) * f x ^ 2 with hN2
  set L1 := ∑ x ∈ B, (G.degree x : ℝ) * f x with hL1
  set D2 := ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 with hD2
  have hD2nn : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL1nn : 0 ≤ L1 := Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hf0 x)
  have hN2nn : 0 ≤ N2 := Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (sq_nonneg _)
  by_cases hz : ∀ x ∈ A, f x = 0
  · have : N2 = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : f x = 0
      · simp [hx]
      · exact absurd (hz x (hA x hx)) hx
    rw [this, zero_pow (by norm_num)]
    exact mul_nonneg (by positivity) hD2nn
  rw [not_forall] at hz
  obtain ⟨x1, hz⟩ := hz
  rw [Classical.not_imp] at hz
  obtain ⟨hx1A, _⟩ := hz
  obtain ⟨x0, hx0A, hmax⟩ := Finset.exists_max_image A f ⟨x1, hx1A⟩
  set Mx := f x0
  have hle : ∀ x, f x ≤ Mx := by
    intro x
    by_cases hx : f x = 0
    · rw [hx]; exact hf0 x0
    · exact hmax x (hA x hx)
  have hMnn : 0 ≤ Mx := hf0 x0
  -- N2 ≤ Mx * L1
  have h1 : N2 ≤ Mx * L1 := by
    rw [hN2, hL1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have := hle x
    have := hf0 x
    have : (0:ℝ) ≤ G.degree x := by positivity
    have : f x ^ 2 ≤ Mx * f x := by nlinarith
    nlinarith
  -- path argument
  set T := ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, |f x ^ 2 - f y ^ 2| with hT
  have h2 : Mx ^ 2 ≤ T := by
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset A
    have hfz : f z = 0 := by
      by_contra h; exact hz (hA z h)
    obtain ⟨w⟩ := hconn.preconnected x0 z
    have ht := walk_tele G (fun x => f x ^ 2) w.bypass
    have hd := darts_le G B (fun x y => |f x ^ 2 - f y ^ 2|) (fun _ _ => abs_nonneg _) ?_
      w.bypass.darts
      (SimpleGraph.Walk.darts_nodup_of_support_nodup (w.bypass_isPath).support_nodup)
    · simp only [hfz] at ht
      have : Mx ^ 2 = f x0 ^ 2 - (0:ℝ) ^ 2 := by simp [Mx]
      linarith
    · intro x y hxy hne
      by_cases hx : f x = 0
      · have hy : f y ≠ 0 := by
          intro hy; apply hne; simp [hx, hy]
        exact hN y (hA y hy) x hxy.symm
      · exact hAB x (hA x hx)
  -- Cauchy-Schwarz
  set S2 := ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (f x + f y) ^ 2 with hS2
  have h3 : T ^ 2 ≤ D2 * S2 := by
    have eT : T = ∑ p ∈ B.sigma (fun x => G.neighborFinset x), |f p.1 - f p.2| * (f p.1 + f p.2) := by
      rw [Finset.sum_sigma, hT]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      rw [show f x ^ 2 - f y ^ 2 = (f x - f y) * (f x + f y) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hf0 x) (hf0 y))]
    have eD : D2 = ∑ p ∈ B.sigma (fun x => G.neighborFinset x), |f p.1 - f p.2| ^ 2 := by
      rw [Finset.sum_sigma, hD2]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      rw [sq_abs]
    have eS : S2 = ∑ p ∈ B.sigma (fun x => G.neighborFinset x), (f p.1 + f p.2) ^ 2 := by
      rw [Finset.sum_sigma, hS2]
    rw [eT, eD, eS]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : S2 ≤ 4 * N2 := by
    have ea : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, f x ^ 2 = N2 := by
      rw [hN2]; apply Finset.sum_congr rfl; intro x _; exact sum_nbr_const G x _
    have eb : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, f y ^ 2
        = ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, f x ^ 2 := by
      apply swap_sum G B (fun _ y => f y ^ 2)
      intro x y hxy hne
      have hy : f y ≠ 0 := by intro h; apply hne; simp [h]
      exact ⟨hN y (hA y hy) x hxy.symm, hAB y (hA y hy)⟩
    have : S2 ≤ ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (2 * f x ^ 2 + 2 * f y ^ 2) := by
      apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
      nlinarith [sq_nonneg (f x - f y)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [eb, ea] at this
    linarith
  -- combine
  have h5 : N2 ^ 4 ≤ 4 * D2 * N2 * L1 ^ 4 := by
    have a1 : N2 ^ 4 ≤ (Mx * L1) ^ 4 := pow_le_pow_left₀ hN2nn h1 4
    have a2 : Mx ^ 4 ≤ T ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg Mx) h2 2
      calc Mx ^ 4 = (Mx ^ 2) ^ 2 := by ring
        _ ≤ T ^ 2 := this
    have a3 : T ^ 2 ≤ 4 * D2 * N2 := by
      calc T ^ 2 ≤ D2 * S2 := h3
        _ ≤ D2 * (4 * N2) := mul_le_mul_of_nonneg_left h4 hD2nn
        _ = 4 * D2 * N2 := by ring
    have hL4 : 0 ≤ L1 ^ 4 := by positivity
    calc N2 ^ 4 ≤ (Mx * L1) ^ 4 := a1
      _ = Mx ^ 4 * L1 ^ 4 := by ring
      _ ≤ (4 * D2 * N2) * L1 ^ 4 := mul_le_mul_of_nonneg_right (a2.trans a3) hL4
  rcases hN2nn.lt_or_eq with hpos | hzero
  · have : N2 * N2 ^ 3 ≤ N2 * (4 * L1 ^ 4 * D2) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero, zero_pow (by norm_num)]
    exact mul_nonneg (by positivity) hD2nn

theorem step [Infinite V] (hconn : G.Connected) (hdeg : ∀ x, 0 < G.degree x) (k : ℕ) :
    (kf G o (2*k) o + kf G o (2*k+1) o) ^ 3 ≤ 128 * (G.degree o : ℝ) ^ 2 *
      ((kf G o (2*k) o + kf G o (2*k+1) o) - (kf G o (2*k+2) o + kf G o (2*k+3) o)) := by
  set R := 2 * k + 4
  set B := ball G o R
  set d := (G.degree o : ℝ)
  have hd : 0 < d := by have := hdeg o; positivity
  have hM : ∀ a b, a + b ≤ R → ∑ x ∈ B, (G.degree x : ℝ) * kf G o a x * kf G o b x
      = d * kf G o (a+b) o := fun a b h => M_eq G o hdeg R a b h
  set g : V → ℝ := fun x => kf G o k x + kf G o (k+1) x with hg
  have hgnn : ∀ x, 0 ≤ g x := fun x => add_nonneg (kf_nonneg G o _ _) (kf_nonneg G o _ _)
  have hA : ∀ x, g x ≠ 0 → x ∈ ball G o (k+1) := by
    intro x hx
    by_cases h : kf G o k x = 0
    · have : kf G o (k+1) x ≠ 0 := by intro h'; apply hx; simp [g, h, h']
      exact kf_supp G o _ _ this
    · exact ball_mono_succ G o k (kf_supp G o _ _ h)
  have hAB : ∀ x ∈ ball G o (k+1), x ∈ B := fun x hx => ball_mono G o (by omega) hx
  have hN : ∀ x ∈ ball G o (k+1), ∀ y, G.Adj x y → y ∈ B :=
    fun x hx y hxy => ball_mono G o (by omega) (ball_adj G o hx hxy)
  have hn := nash G hconn g hgnn (ball G o (k+1)) B hA hAB hN
  -- N2
  have eN2 : ∑ x ∈ B, (G.degree x : ℝ) * g x ^ 2
      = d * kf G o (k+k) o + 2 * (d * kf G o (k+(k+1)) o) + d * kf G o ((k+1)+(k+1)) o := by
    rw [← hM k k (by omega), ← hM k (k+1) (by omega), ← hM (k+1) (k+1) (by omega),
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; simp only [g]; ring
  have eL1 : ∑ x ∈ B, (G.degree x : ℝ) * g x = 2 * d := by
    have := mass_eq G o hdeg R k (by omega)
    have := mass_eq G o hdeg R (k+1) (by omega)
    have e : ∑ x ∈ B, (G.degree x : ℝ) * g x
        = ∑ x ∈ B, (G.degree x : ℝ) * kf G o k x + ∑ x ∈ B, (G.degree x : ℝ) * kf G o (k+1) x := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; simp only [g]; ring
    rw [e]; linarith
  -- D2
  have eX : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, 2 * g x * g y
      = 2 * (d * kf G o (k+(k+1)) o + d * kf G o (k+(k+2)) o + d * kf G o ((k+1)+(k+1)) o
          + d * kf G o ((k+1)+(k+2)) o) := by
    rw [← hM k (k+1) (by omega), ← hM k (k+2) (by omega), ← hM (k+1) (k+1) (by omega),
      ← hM (k+1) (k+2) (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]
    have e : ∑ y ∈ G.neighborFinset x, g y = (G.degree x : ℝ) * kf G o (k+1) x
        + (G.degree x : ℝ) * kf G o (k+2) x := by
      rw [kf_succ G o k x (hdeg x), kf_succ G o (k+1) x (hdeg x), ← Finset.sum_add_distrib]
    rw [e]; simp only [g]; ring
  have eG2 : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, g x ^ 2 = ∑ x ∈ B, (G.degree x : ℝ) * g x ^ 2 := by
    apply Finset.sum_congr rfl; intro x _; exact sum_nbr_const G x _
  have eG2' : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, g y ^ 2
      = ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, g x ^ 2 := by
    apply swap_sum G B (fun _ y => g y ^ 2)
    intro x y hxy hne
    have hy : g y ≠ 0 := by intro h; apply hne; simp [h]
    exact ⟨hN y (hA y hy) x hxy.symm, hAB y (hA y hy)⟩
  have eD2 : ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2
      = ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, g x ^ 2 + ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, g y ^ 2
        - ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, 2 * g x * g y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _; ring
  rw [eD2, eG2', eG2, eN2, eX, eL1] at hn
  have i1 : k + k = 2 * k := by omega
  have i2 : k + (k + 1) = 2 * k + 1 := by omega
  have i3 : k + 1 + (k + 1) = 2 * k + 2 := by omega
  have i4 : k + (k + 2) = 2 * k + 2 := by omega
  have i5 : k + 1 + (k + 2) = 2 * k + 3 := by omega
  rw [i1, i2, i3, i4, i5] at hn
  have c0 := kf_nonneg G o (2*k) o
  have c1 := kf_nonneg G o (2*k+1) o
  have c2 := kf_nonneg G o (2*k+2) o
  have c3 := kf_nonneg G o (2*k+3) o
  set s := kf G o (2*k) o + kf G o (2*k+1) o
  set N := d * kf G o (2*k) o + 2 * (d * kf G o (2*k+1) o) + d * kf G o (2*k+2) o
  have hsN : d * s ≤ N := by simp only [s, N]; nlinarith
  have hs0 : 0 ≤ s := by positivity
  have hcube : (d * s) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hsN 3
  have key : d ^ 3 * s ^ 3 ≤ d ^ 3 * (128 * d ^ 2 *
      (s - (kf G o (2*k+2) o + kf G o (2*k+3) o))) := by
    have : N + N - 2 * (d * kf G o (2 * k + 1) o + d * kf G o (2 * k + 2) o +
        d * kf G o (2 * k + 2) o + d * kf G o (2 * k + 3) o)
        = 2 * d * (s - (kf G o (2*k+2) o + kf G o (2*k+3) o)) := by
      simp only [N, s]; ring
    rw [this] at hn
    calc d ^ 3 * s ^ 3 = (d * s) ^ 3 := by ring
      _ ≤ N ^ 3 := hcube
      _ ≤ 4 * (2 * d) ^ 4 * (2 * d * (s - (kf G o (2*k+2) o + kf G o (2*k+3) o))) := hn
      _ = d ^ 3 * (128 * d ^ 2 * (s - (kf G o (2*k+2) o + kf G o (2*k+3) o))) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

omit [G.LocallyFinite] in
theorem seq_bound (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (K : ℝ) (hK : 0 < K)
    (hstep : ∀ n, s n ^ 3 ≤ K * (s n - s (n+1))) : ∀ n : ℕ, (n : ℝ) * s n ^ 2 ≤ K := by
  have Q : ∀ n : ℕ, s n = 0 ∨ (0 < s n ∧ (n : ℝ) * s n ^ 2 ≤ K) := by
    intro n
    induction n with
    | zero =>
      by_cases h : s 0 = 0
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_le_of_ne (hs0 0) (Ne.symm h), by simp; linarith⟩
    | succ n ih =>
      have hst := hstep n
      have hs1 := hs0 (n+1)
      rcases ih with h | ⟨hpos, hb⟩
      · left
        rw [h] at hst
        have : s (n+1) ≤ 0 := by nlinarith
        linarith
      · by_cases h1 : s (n+1) = 0
        · exact Or.inl h1
        right
        have hp1 : 0 < s (n+1) := lt_of_le_of_ne hs1 (Ne.symm h1)
        refine ⟨hp1, ?_⟩
        set a := s n
        set b := s (n+1)
        have hab : b ≤ a := by
          have : 0 < a ^ 3 := by positivity
          nlinarith
        have e1 : a ^ 3 * (a + b) ≤ K * (a - b) * (a + b) :=
          mul_le_mul_of_nonneg_right hst (by positivity)
        have e2 : a ^ 2 * b ^ 2 ≤ a ^ 3 * (a + b) := by
          have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs1 hab 2
          have h3 : a ^ 2 * b ^ 2 ≤ a ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
          nlinarith [pow_pos hpos 3]
        have e3 : ((n:ℝ) + 1) * b ^ 2 * a ^ 2 ≤ K * a ^ 2 := by
          have : (n:ℝ) * a ^ 2 * b ^ 2 ≤ K * b ^ 2 := mul_le_mul_of_nonneg_right hb (by positivity)
          nlinarith
        have ha2 : 0 < a ^ 2 := by positivity
        push_cast
        nlinarith
  intro n
  rcases Q n with h | h
  · rw [h]; nlinarith
  · exact h.2

theorem ev_small (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (K : ℝ) (_hK : 0 < K)
    (hb : ∀ n : ℕ, (n : ℝ) * p n ^ 2 ≤ K) (c : ℝ) (hc : 0 < c) (m : ℝ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    ∀ᶠ n : ℕ in atTop, p n / (c * (m * (n : ℝ)) ^ (-(1/4 : ℝ))) < 1/2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * K ^ 2 / c ^ 4)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnN : (N:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hmn : 0 < m * (n:ℝ) := by positivity
  set x := (m * (n : ℝ)) ^ (-(1/4 : ℝ)) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos hmn _
  have hx4 : x ^ 4 = (m * n)⁻¹ := by
    rw [hx, ← Real.rpow_mul_natCast hmn.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv, mul_comm]
  have hpb := hb n
  have hpn := hp0 n
  -- (2 p)^4 < (c x)^4
  have h4 : (2 * p n) ^ 4 < (c * x) ^ 4 := by
    have e1 : (2 * p n) ^ 4 * (n:ℝ) ^ 2 ≤ 16 * K ^ 2 := by
      have : ((n:ℝ) * p n ^ 2) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hpb 2
      nlinarith
    have e2 : (c * x) ^ 4 = c ^ 4 / (m * n) := by rw [mul_pow, hx4]; ring
    rw [e2, lt_div_iff₀ hmn]
    have hc4 : 0 < c ^ 4 := by positivity
    have : 32 * K ^ 2 < c ^ 4 * N := by
      rw [div_lt_iff₀ hc4] at hN; linarith
    have hNn : c ^ 4 * (N:ℝ) < c ^ 4 * n := by
      apply mul_lt_mul_of_pos_left _ hc4; linarith
    have : (2 * p n) ^ 4 * (n:ℝ) ^ 2 * 2 < c ^ 4 * n * n := by nlinarith
    have hpos4 : 0 ≤ (2 * p n) ^ 4 := by positivity
    nlinarith
  have h2 : 2 * p n < c * x := by
    by_contra hcon
    push Not at hcon
    have := pow_le_pow_left₀ (by positivity) hcon 4
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

end OMA.S_mo_267118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267118.main) := by
  intro h
  obtain ⟨V, G, inst, o, hinf, hconn, c, hc, hif⟩ := h (1/4) (by norm_num) (by norm_num)
  have hdeg : ∀ x, 0 < G.degree x := fun x => hconn.preconnected.degree_pos_of_nontrivial x
  set K := 128 * (G.degree o : ℝ) ^ 2 with hKdef
  have hK : 0 < K := by have := hdeg o; positivity
  have hs := OMA.S_mo_267118.seq_bound
    (fun k => OMA.S_mo_267118.kf G o (2*k) o + OMA.S_mo_267118.kf G o (2*k+1) o)
    (fun k => add_nonneg (OMA.S_mo_267118.kf_nonneg G o _ _) (OMA.S_mo_267118.kf_nonneg G o _ _))
    K hK (fun k => by
      have := OMA.S_mo_267118.step G o hconn hdeg k
      simp only [show 2 * (k+1) = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 3 by ring]
      exact this)
  have hb : ∀ n : ℕ, (n : ℝ) * OMA.S_mo_267118.returnProb G o (2 * n) ^ 2 ≤ K := by
    intro n
    have h1 := hs n
    rw [OMA.S_mo_267118.returnProb_eq]
    have a0 := OMA.S_mo_267118.kf_nonneg G o (2*n) o
    have a1 := OMA.S_mo_267118.kf_nonneg G o (2*n+1) o
    have : OMA.S_mo_267118.kf G o (2*n) o ^ 2 ≤
        (OMA.S_mo_267118.kf G o (2*n) o + OMA.S_mo_267118.kf G o (2*n+1) o) ^ 2 :=
      pow_le_pow_left₀ a0 (by linarith) 2
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have hp0 : ∀ n : ℕ, 0 ≤ OMA.S_mo_267118.returnProb G o (2 * n) := by
    intro n; rw [OMA.S_mo_267118.returnProb_eq]; exact OMA.S_mo_267118.kf_nonneg G o _ _
  split_ifs at hif
  · have ev := OMA.S_mo_267118.ev_small (fun n => OMA.S_mo_267118.returnProb G o (2 * n)) hp0 K hK
      hb c hc 1 le_rfl (by norm_num)
    simp only [one_mul] at ev
    have ev2 := hif.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
    obtain ⟨n, h1, h2⟩ := (ev.and ev2).exists
    linarith
  · have hmono : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := id) (fun n => by simp only [id]; omega) Filter.tendsto_id
    have hif' := hif.comp hmono
    have ev := OMA.S_mo_267118.ev_small (fun n => OMA.S_mo_267118.returnProb G o (2 * n)) hp0 K hK
      hb c hc 2 (by norm_num) le_rfl
    have ev2 := hif'.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
    obtain ⟨n, h1, h2⟩ := (ev.and ev2).exists
    simp only [Function.comp, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
