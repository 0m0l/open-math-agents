import OMAStatements.S_mo_500004

namespace OMA.S_mo_500004

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem depth_le (U : Set E) (x y : E) : depth U x ≤ depth U y + dist x y :=
  infDist_le_infDist_add_dist

omit [NormedSpace ℝ E] in
private theorem depth_pos {U : Set E} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    {x : E} (hx : x ∈ U) : 0 < depth U x :=
  (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)

omit [NormedSpace ℝ E] in
private theorem walkAppend {P : E → ℝ → Prop} {n m : ℕ} {x y z : E}
    (h : BallWalk P n x y) (g : BallWalk P m y z) : BallWalk P (n + m) x z := by
  induction h with
  | nil => simpa using g
  | @cons j a b d c r hc ha hb hh ih =>
    simpa only [Nat.add_right_comm] using BallWalk.cons c r hc ha hb (ih g)

omit [NormedSpace ℝ E] in
private theorem walkMap {P Q : E → ℝ → Prop} {n : ℕ} {x y : E}
    (h : BallWalk P n x y) (f : ∀ c r, P c r → Q c r) : BallWalk Q n x y := by
  induction h with
  | nil x => exact .nil x
  | cons c r hc ha hb _ ih => exact .cons c r (f c r hc) ha hb ih

omit [NormedSpace ℝ E] in
private theorem walkReverse {P : E → ℝ → Prop} {n : ℕ} {x y : E}
    (h : BallWalk P n x y) : BallWalk P n y x := by
  induction h with
  | nil x => exact .nil x
  | cons c r hc ha hb _ ih => exact walkAppend ih (.cons c r hc hb ha (.nil _))

omit [NormedSpace ℝ E] in
private theorem ballBounds {U : Set E} {M : ℝ} {c z : E} {r : ℝ} (hM : 0 < M)
    (h : NTBall U M c r) (hz : z ∈ ball c r) :
    r < M * depth U z ∧ depth U z < (M + 2) * r := by
  have hz' : dist z c < r := hz
  have hl : r / M < depth U z := by linarith [h.2.2.1, depth_le U c z, dist_comm c z]
  have hu := depth_le U z c
  constructor
  · simpa only [mul_comm] using (div_lt_iff₀ hM).mp hl
  · linarith [h.2.2.2]

omit [NormedSpace ℝ E] in
private theorem ntMono {U : Set E} {M K : ℝ} {c : E} {r : ℝ}
    (hM : 0 < M) (hMK : M ≤ K) (h : NTBall U M c r) : NTBall U K c r := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left h.1.le hM hMK).trans_lt h.2.2.1
  · exact h.2.2.2.trans_le (mul_le_mul_of_nonneg_left hMK h.1.le)

private def Rich (U : Set E) (K : ℝ) (a b c : E) (r : ℝ) : Prop :=
  NTBall U K c r ∧ min (infDist a (ball c r)) (infDist b (ball c r)) < K * r

omit [NormedSpace ℝ E] in
private theorem improve {U : Set E} {M K : ℝ} (hM : 1 < M) (hMK : M ≤ K)
    {a b anchor : E} (ha : anchor = a ∨ anchor = b) {n : ℕ} {x y : E}
    (h : BallWalk (NTBall U M) n x y) {L : ℝ} (hL : 1 ≤ L)
    (hx : dist anchor x ≤ L * depth U x)
    (hK : L * ((M + 4)^2)^(n + 1) ≤ K) : BallWalk (Rich U K a b) n x y := by
  let A := (M + 4)^2
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hMA : M + 2 < A := by dsimp [A]; nlinarith
  induction h generalizing L with
  | nil x => exact .nil x
  | @cons j u v w c r hc hu hv _ ih =>
    have grow : L * A * A^(j + 1) ≤ K := by
      change L * A^((j + 1) + 1) ≤ K at hK
      convert hK using 1
      rw [pow_succ]
      ring
    have hLA : L * A ≤ K :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)).trans grow
    have b₁ := (ballBounds (by linarith : 0 < M) hc hu).2
    have b₂ := (ballBounds (by linarith : 0 < M) hc hv).1
    have hdist : dist u v < 2 * r := by
      have h₁ : dist u c < r := hu
      have h₂ : dist v c < r := hv
      linarith [dist_triangle_right u v c]
    have hbase : dist anchor u ≤ L * ((M + 2) * r) :=
      hx.trans (mul_le_mul_of_nonneg_left b₁.le (by linarith))
    have hrad : min (infDist a (ball c r)) (infDist b (ball c r)) < K * r := by
      have hmin : min (infDist a (ball c r)) (infDist b (ball c r)) ≤ dist anchor u := by
        rcases ha with rfl | rfl
        · exact (min_le_left ..).trans (infDist_le_dist_of_mem hu)
        · exact (min_le_right ..).trans (infDist_le_dist_of_mem hu)
      have hh : L * (M + 2) < K :=
        (mul_lt_mul_of_pos_left hMA (by linarith)).trans_le hLA
      have hmul := mul_lt_mul_of_pos_right hh hc.1
      exact hmin.trans_lt (hbase.trans_lt (by simpa only [mul_assoc] using hmul))
    have hnext : dist anchor v ≤ (L * A) * depth U v := by
      have h₁ : dist anchor v ≤ (L * (M + 4)) * r := by
        have h₂ := mul_nonneg (show 0 ≤ L - 1 by linarith) hc.1.le
        nlinarith [dist_triangle anchor u v]
      have h₂ := mul_le_mul_of_nonneg_left b₂.le
        (show 0 ≤ L * (M + 4) by positivity)
      have h₃ := mul_nonneg (show 0 ≤ 4 * L * (M + 4) by positivity)
        (show 0 ≤ depth U v by exact infDist_nonneg)
      dsimp [A]
      nlinarith only [h₁, h₂, h₃]
    exact .cons c r ⟨ntMono (by linarith) hMK hc, hrad⟩ hu hv
      (ih (one_le_mul_of_one_le_of_one_le hL hA) hnext grow)

private theorem nearFrontier {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {t : ℝ} (ht : 0 < t) (h : ∃ p ∈ Uᶜ, dist p x < t) :
    ∃ q ∈ frontier U, dist x q < t := by
  obtain ⟨p, hp, hpt⟩ := h
  by_contra! hn
  have hd : ball x t ∩ (closure U ∩ Uᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hb : dist q x < t := hq.1
    have hf : q ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact hq.2
    exact (not_lt_of_ge (hn q hf)) (by rwa [dist_comm])
  have hs : ball x t ⊆ closure U ∪ Uᶜ := by
    intro q _
    by_cases hq : q ∈ U
    · exact Or.inl (subset_closure hq)
    · exact Or.inr hq
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_ball : IsPreconnected (ball x t)) (closure U) Uᶜ
      isClosed_closure hU.isClosed_compl hs hd with he | he
  · have hh : p ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨he hpt, hp⟩
    exact (not_lt_of_ge (hn p hh)) (by rwa [dist_comm])
  · exact he (mem_ball_self ht) hx

private theorem raised {U : Set E} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    {M R : ℝ} (hm : 1 < M) (ic : Corkscrew U M R) {x : E} (hx : x ∈ U)
    {t : ℝ} (ht : 0 < t) (hR : t < R) :
    ∃ z ∈ U, t / M < depth U z ∧ dist x z ≤ 2 * t := by
  by_cases hh : t / M < depth U x
  · exact ⟨x, hx, hh, by simpa using (show 0 ≤ 2 * t by positivity)⟩
  · have hb : depth U x < t := (not_lt.mp hh).trans_lt (div_lt_self ht hm)
    obtain ⟨p, hp, hpx⟩ := (infDist_lt_iff hne).mp hb
    obtain ⟨q, hq, hxq⟩ := nearFrontier hU hx ht ⟨p, hp, by rwa [dist_comm]⟩
    obtain ⟨z, hz, hzt, hzq⟩ := ic q hq t ht hR
    exact ⟨z, hz, hzt, by linarith [dist_triangle_right x z q, dist_comm x z]⟩

private theorem forwardAt {U : Set E} (hU : IsOpen U) {M R D : ℝ} {N : ℕ}
    (hm : 1 < M) (hR : 0 < R) (hD : 2 ≤ D) (hne : Uᶜ.Nonempty)
    (ic : Corkscrew U M R) (hc : HarnackAt U M ((D + 10) * M) N)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U) (hdiam : dist a b ≤ D * (R / 2))
    {ε : ℝ} (hε : 0 < ε) (hea : ε < depth U a) (heb : ε < depth U b)
    {k : ℕ} (hk : 0 < k) (hab : dist a b < (2 : ℝ)^k * ε) :
    let K := max (3 * (N : ℝ)) (((M + 4)^2)^(N + 2))
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ K * k ∧ BallWalk (Rich U K a b) n a b := by
  let A := (M + 4)^2
  let K : ℝ := max (3 * (N : ℝ)) (A^(N + 2))
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hAM : 2 * M ≤ A := by dsimp [A]; nlinarith
  have hMK : M ≤ K := calc
    M ≤ A := by linarith
    _ = A^1 := (pow_one A).symm
    _ ≤ A^(N+2) := pow_le_pow_right₀ hA (by omega)
    _ ≤ K := le_max_right ..
  have mpos : 0 < M := by linarith
  let T (i : ℕ) := min ((2 : ℝ)^i * ε) (R / 2)
  have tp (i : ℕ) : 0 < T i := lt_min (by positivity) (by positivity)
  have tcap (i : ℕ) : T i < R := (min_le_right ..).trans_lt (by linarith)
  have tinc (i : ℕ) : T (i + 1) ≤ 2 * T i := by
    dsimp [T]
    rw [pow_succ, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_min
    · linarith [min_le_left ((2 : ℝ)^i * 2 * ε) (R / 2)]
    · linarith [min_le_right ((2 : ℝ)^i * 2 * ε) (R / 2)]
  have block {o u v : E} (ho : o = a ∨ o = b) (hu : u ∈ U) (hv : v ∈ U)
      {t : ℝ} (ht : 0 < t) (hdu : t / M < depth U u) (hdv : t / M < depth U v)
      (hclose : dist o u ≤ 2 * t) (huv : dist u v < (D + 10) * t) :
      ∃ n, 0 < n ∧ n ≤ N ∧ BallWalk (Rich U K a b) n u v := by
    have hp : ((D + 10) * M) * (t / M) = (D + 10) * t := by field_simp
    obtain ⟨n, hn, hnN, hw⟩ := hc u hu v hv (t / M) (by positivity)
      hdu hdv (hp ▸ huv)
    refine ⟨n, hn, hnN, improve hm hMK ho hw hA ?_ ?_⟩
    · exact hclose.trans ((by
        have hh := (div_lt_iff₀ mpos).mp hdu
        linarith : 2 * t ≤ (2*M) * depth U u).trans
          (mul_le_mul_of_nonneg_right hAM infDist_nonneg))
    · rw [← pow_succ']
      exact (pow_le_pow_right₀ hA (by omega : n + 1 + 1 ≤ N+2)).trans (le_max_right ..)
  have climb (o : E) (ho : o = a ∨ o = b) (hou : o ∈ U) (hoe : ε < depth U o)
      (i : ℕ) : ∃ u ∈ U, T i / M < depth U u ∧ dist o u ≤ 2 * T i ∧
        ∃ n ≤ i * N, BallWalk (Rich U K a b) n o u := by
    induction i with
    | zero =>
      refine ⟨o, hou, ?_, ?_, 0, by omega, .nil o⟩
      · exact ((div_le_self (tp 0).le (by linarith)).trans
          (by simpa [T] using min_le_left ε (R / 2))).trans_lt hoe
      · simpa using (tp 0).le
    | succ i ih =>
      obtain ⟨u, hu, hdu, hclose, n, hn, hw⟩ := ih
      obtain ⟨v, hv, hdv, hvclose⟩ := raised hU hne hm ic hou (tp (i+1)) (tcap (i+1))
      have hmono : T i ≤ T (i+1) := by
        dsimp [T]
        apply min_le_min _ le_rfl
        rw [pow_succ]
        nlinarith [mul_pos (show 0 < (2 : ℝ)^i by positivity) hε]
      obtain ⟨j, _, hj, hp⟩ := block ho hu hv (tp i) hdu
        ((div_le_div_of_nonneg_right hmono mpos.le).trans_lt hdv) hclose (by
          have h₁ := dist_triangle_right u v o
          rw [dist_comm u o, dist_comm v o] at h₁
          nlinarith [tinc i, mul_pos (show 0 < D by linarith) (tp i)])
      exact ⟨v, hv, hdv, hvclose, n+j, by rw [Nat.add_mul]; omega, walkAppend hw hp⟩
  obtain ⟨u, hu, hdu, huc, n, hn, hleft⟩ := climb a (Or.inl rfl) ha hea k
  obtain ⟨v, hv, hdv, hvc, j, hj, hright⟩ := climb b (Or.inr rfl) hb heb k
  have hd : dist a b ≤ D * T k := by
    dsimp [T]
    rw [mul_min_of_nonneg _ _ (show 0 ≤ D by linarith)]
    exact le_min (hab.le.trans (le_mul_of_one_le_left (by positivity) (by linarith))) hdiam
  obtain ⟨l, hl, hlN, hmid⟩ := block (Or.inl rfl) hu hv (tp k) hdu hdv huc (by
    have h₁ := dist_triangle u a v
    have h₂ := dist_triangle a b v
    rw [dist_comm u a] at h₁
    nlinarith [tp k])
  refine ⟨n + l + j, by omega, ?_, walkAppend (walkAppend hleft hmid) (walkReverse hright)⟩
  have hsum : n+l+j ≤ 3 * N * k := by
    have hh : N ≤ k * N := by simpa using Nat.mul_le_mul_right N hk
    have he : 3 * N * k = 3 * (k * N) := by ring
    rw [he]
    omega
  exact (by exact_mod_cast hsum : ((n + l + j : ℕ) : ℝ) ≤ 3 * N * k).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

private theorem forward {U : Set E} (hU : IsOpen U) {M R D : ℝ} {N : ℕ}
    (hm : 1 < M) (hR : 0 < R) (hD : 2 ≤ D) (hne : Uᶜ.Nonempty)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D * (R / 2))
    (ic : Corkscrew U M R) (hc : HarnackAt U M ((D + 10) * M) N) :
    Star U (max (3 * (N : ℝ)) (((M + 4)^2)^(N + 2))) := by
  intro a ha b hb ε hε hea heb k hk hab
  exact forwardAt hU hm hR hD hne ic hc ha hb (hdiam a ha b hb) hε hea heb hk hab

private theorem forwardAllScales {U : Set E} (hU : IsOpen U) {M : ℝ} {N : ℕ}
    (hm : 1 < M) (hne : Uᶜ.Nonempty) (ic : ∀ R > 0, Corkscrew U M R)
    (hc : HarnackAt U M (12 * M) N) :
    Star U (max (3 * (N : ℝ)) (((M + 4)^2)^(N + 2))) := by
  intro a ha b hb ε hε hea heb k hk hab
  have hc' : HarnackAt U M ((2 + 10) * M) N := by
    simpa only [show (2 + 10 : ℝ) = 12 by norm_num] using hc
  let R := dist a b + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : dist a b ≤ 2 * (R / 2) := by dsimp [R]; linarith
  exact forwardAt hU hm hR le_rfl hne (ic R hR) hc' ha hb hd hε hea heb hk hab

private theorem walkCross {P : E → ℝ → Prop} {q x y : E} {n : ℕ} {s : ℝ}
    (h : BallWalk P n x y) (hx : dist x q < s) (hy : s ≤ dist y q) :
    ∃ c r z, P c r ∧ z ∈ ball c r ∧ dist z q = s := by
  induction h with
  | nil => exact (not_lt_of_ge hy hx).elim
  | @cons j u v w c r hc hu hv htail ih =>
    by_cases hh : dist v q < s
    · exact ih hh hy
    · obtain ⟨z, hz, hze⟩ := (isPreconnected_ball.intermediate_value hu hv
          (continuous_id.dist continuous_const).continuousOn)
          (show s ∈ Icc (dist u q) (dist v q) from ⟨hx.le, le_of_not_gt hh⟩)
      exact ⟨c, r, z, hc, hz, hze⟩

omit [NormedSpace ℝ E] in
private theorem richPoint {U : Set E} {M : ℝ} (hm : 0 < M)
    {a b c z : E} {r : ℝ} (h : Rich U M a b c r) (hz : z ∈ ball c r) :
    min (dist a z) (dist b z) < M * (M + 2) * depth U z := by
  have hmin : min (dist a z) (dist b z) < (M + 2) * r := by
    have aux (p : E) (hp : infDist p (ball c r) < M*r) : dist p z < (M+2)*r := by
      obtain ⟨w, hw, hd⟩ := (infDist_lt_iff ⟨z, hz⟩).mp hp
      have h₁ : dist w c < r := hw
      have h₂ : dist z c < r := hz
      linarith [dist_triangle p w z, dist_triangle_right w z c]
    rcases min_lt_iff.mp h.2 with h₁ | h₂
    · exact (min_le_left ..).trans_lt (aux a h₁)
    · exact (min_le_right ..).trans_lt (aux b h₂)
  exact hmin.trans (by
    simpa only [mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left (ballBounds hm h.1 hz).1 (show 0 < M+2 by linarith))

omit [NormedSpace ℝ E] in
private theorem starWalk {U : Set E} {M : ℝ} (star : Star U M)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U) {ε C : ℝ}
    (hε : 0 < ε) (hda : ε < depth U a) (hdb : ε < depth U b)
    (hd : dist a b < C*ε) :
    ∃ k n : ℕ, 0 < k ∧ 0 < n ∧ (n : ℝ) ≤ M*k ∧ BallWalk (Rich U M a b) n a b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hpow : C ≤ (2 : ℝ)^(k+1) :=
    hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨n, hn, hnm, hwalk⟩ := star a ha b hb ε hε hda hdb (k+1) (by omega)
    (hd.trans_le (mul_le_mul_of_nonneg_right hpow hε.le))
  exact ⟨k+1, n, by omega, hn, hnm, hwalk⟩

private theorem corkscrewOfFar {U : Set E} (hU : IsOpen U) {M : ℝ}
    (hm : 1 < M) (star : Star U M) {p q : E} (hp : p ∈ U) (hq : q ∈ frontier U)
    {r : ℝ} (hr : 0 < r) (hfar : r / 4 ≤ dist p q) :
    ∃ z ∈ U, r / (16 * M * (M + 2)) < depth U z ∧ dist z q < r := by
  rw [frontier, hU.interior_eq] at hq
  have hne : Uᶜ.Nonempty := ⟨q, hq.2⟩
  obtain ⟨a, ha, haq⟩ := Metric.mem_closure_iff.mp hq.1 (r/16) (by positivity)
  rw [dist_comm] at haq
  let ε := min (depth U a) (depth U p) / 2
  have hε : 0 < ε := half_pos (lt_min (depth_pos hU hne ha) (depth_pos hU hne hp))
  have h₁ : ε < depth U a := by
    dsimp [ε] at hε ⊢
    linarith [min_le_left (depth U a) (depth U p)]
  have h₂ : ε < depth U p := by
    dsimp [ε] at hε ⊢
    linarith [min_le_right (depth U a) (depth U p)]
  obtain ⟨_, _, _, _, _, hwalk⟩ := starWalk star ha hp hε h₁ h₂
    (show dist a p < (dist a p / ε + 1) * ε by rw [add_mul, div_mul_cancel₀ _ hε.ne']; linarith)
  obtain ⟨c, s, z, hc, hz, hzq⟩ := walkCross hwalk
    (show dist a q < r/8 by linarith) (show r/8 ≤ dist p q by linarith)
  have hdist : r/16 < min (dist a z) (dist p z) := by
    apply lt_min
    · linarith [dist_triangle_right z q a, dist_triangle z a q, dist_comm a z]
    · linarith [dist_triangle p z q]
  refine ⟨z, hc.1.2.1 hz, ?_, by linarith⟩
  apply (div_lt_iff₀ (by positivity : 0 < 16*M*(M+2))).2
  have hlt := hdist.trans (richPoint (by linarith) hc hz)
  linarith

private theorem corkscrewFullScale {U : Set E} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    {p : E} (hp : p ∈ U) {M R : ℝ} (hm : 1 < M) (star : Star U M) :
    Corkscrew U (max (16 * M * (M + 2)) (R / depth U p)) R := by
  intro q hq r hr hrR
  have hK : 0 < 16 * M * (M + 2) := by positivity
  by_cases hfar : r / 4 ≤ dist p q
  · obtain ⟨z, hz, hd, hzq⟩ := corkscrewOfFar hU hm star hp hq hr hfar
    exact ⟨z, hz, (div_le_div_of_nonneg_left hr.le hK (le_max_left ..)).trans_lt hd, hzq⟩
  -- If the reference point is too close for a crossing, use it directly.
  · have hdp := depth_pos hU hne hp
    have hscale := (div_le_iff₀ hdp).mp
      (le_max_right (16 * M * (M + 2)) (R / depth U p))
    refine ⟨p, hp, ?_, by linarith⟩
    apply (div_lt_iff₀ (hK.trans_le (le_max_left ..))).2
    simpa only [mul_comm] using hrR.trans_le hscale

private theorem corkscrewWithinDiameter {U : Set E} (hU : IsOpen U)
    {M R : ℝ} (hm : 1 < M) (star : Star U M)
    (hdiam : ∃ x ∈ U, ∃ y ∈ U, R / 2 < dist x y) :
    Corkscrew U (16 * M * (M + 2)) R := by
  intro q hq r hr hrR
  obtain ⟨x, hx, y, hy, hxy⟩ := hdiam
  by_cases h : r / 4 ≤ dist x q
  · exact corkscrewOfFar hU hm star hx hq hr h
  · exact corkscrewOfFar hU hm star hy hq hr (by linarith [dist_triangle_right x y q])

omit [NormedSpace ℝ E] in
private theorem starHarnack {U : Set E} {M : ℝ} (star : Star U M) :
    ∀ C : ℝ, ∃ N, HarnackAt U M C N := by
  intro C
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨⌈M * (k+1 : ℕ)⌉₊, ?_⟩
  intro a ha b hb ε hε hda hdb hd
  have hpow : C ≤ (2 : ℝ)^(k+1) :=
    hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨n, hn, hnm, hw⟩ := star a ha b hb ε hε hda hdb (k+1) (by omega)
    (hd.trans_le (mul_le_mul_of_nonneg_right hpow hε.le))
  refine ⟨n, hn, ?_, walkMap hw (fun _ _ h => h.1)⟩
  exact_mod_cast hnm.trans (Nat.le_ceil _)

private theorem reDiff (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  simpa [dist_eq_norm] using Complex.abs_re_le_norm (z - w)

private theorem imDiff (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  simpa [dist_eq_norm] using Complex.abs_im_le_norm (z - w)

private theorem distUpper (z w : ℂ) : dist z w ≤ |z.re - w.re| + |z.im - w.im| := by
  rw [dist_eq_norm]
  calc
    ‖z-w‖ = ‖((z-w).re : ℂ) + ((z-w).im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖((z-w).re : ℂ)‖ + ‖((z-w).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = _ := by simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.sub_re, Complex.sub_im, Real.norm_eq_abs]

private def core (L e : ℝ) : Set ℂ :=
  {z | |z.im| ≤ 1-e ∧ (L = 0 ∨ |z.re| ≤ L-e)}

private theorem stripOpen (L : ℝ) : IsOpen (strip L) := by
  have hi := isOpen_lt Complex.continuous_im.abs (continuous_const : Continuous fun _ : ℂ => (1 : ℝ))
  have hr := isOpen_lt Complex.continuous_re.abs (continuous_const : Continuous fun _ : ℂ => L)
  by_cases h : L = 0
  · simpa [strip, h] using hi
  · simp only [strip, h, false_or]
    exact hi.inter hr

private theorem coreClosed (L e : ℝ) : IsClosed (core L e) := by
  have hi := isClosed_le Complex.continuous_im.abs
    (continuous_const : Continuous fun _ : ℂ => 1-e)
  have hr := isClosed_le Complex.continuous_re.abs (continuous_const : Continuous fun _ : ℂ => L-e)
  by_cases h : L = 0
  · simpa [core, h] using hi
  · simp only [core, h, false_or]
    exact hi.inter hr

private theorem absCombo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x+b*y| ≤ a*|x|+b*|y| := by
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

private theorem stripConvex (L : ℝ) : Convex ℝ (strip L) := by
  intro z hz w hw a b ha hb hab
  change |z.im| < 1 ∧ (L = 0 ∨ |z.re| < L) at hz
  change |w.im| < 1 ∧ (L = 0 ∨ |w.re| < L) at hw
  have bound {x y R : ℝ} (hx : |x| < R) (hy : |y| < R) : |a*x+b*y| < R := by
    have h₁ := mul_le_mul_of_nonneg_left hx.le ha
    have h₂ := mul_le_mul_of_nonneg_left hy.le hb
    have hh : a*|x|+b*|y| < a*R+b*R := by
      by_cases h : 0 < a
      · linarith [mul_lt_mul_of_pos_left hx h]
      · have h' : 0 < b := by linarith
        linarith [mul_lt_mul_of_pos_left hy h']
    rw [← add_mul, hab, one_mul] at hh
    exact (absCombo ha hb).trans_lt hh
  change |(a • z + b • w).im| < 1 ∧ (L = 0 ∨ |(a • z+b • w).re| < L)
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re]
  refine ⟨bound hz.1 hw.1, ?_⟩
  by_cases h : L = 0
  · exact Or.inl h
  · exact Or.inr (bound (hz.2.resolve_left h) (hw.2.resolve_left h))

private theorem coreConvex (L e : ℝ) : Convex ℝ (core L e) := by
  intro z hz w hw a b ha hb hab
  change |z.im| ≤ 1-e ∧ (L = 0 ∨ |z.re| ≤ L-e) at hz
  change |w.im| ≤ 1-e ∧ (L = 0 ∨ |w.re| ≤ L-e) at hw
  have bound {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : |a*x+b*y| ≤ R := by
    have h₁ := mul_le_mul_of_nonneg_left hx ha
    have h₂ := mul_le_mul_of_nonneg_left hy hb
    have hh := add_le_add h₁ h₂
    rw [← add_mul, hab, one_mul] at hh
    exact (absCombo ha hb).trans hh
  change |(a • z + b • w).im| ≤ 1-e ∧ (L = 0 ∨ |(a • z+b • w).re| ≤ L-e)
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re]
  refine ⟨bound hz.1 hw.1, ?_⟩
  by_cases h : L = 0
  · exact Or.inl h
  · exact Or.inr (bound (hz.2.resolve_left h) (hw.2.resolve_left h))

private theorem stripNonempty (L : ℝ) : (strip L)ᶜ.Nonempty :=
  ⟨Complex.I, by simp [strip]⟩

private theorem coreDepth {L e : ℝ} {z : ℂ} (hz : z ∈ core L e) :
    e ≤ depth (strip L) z := by
  apply (le_infDist (stripNonempty L)).2
  intro w hw
  change |z.im| ≤ 1-e ∧ (L = 0 ∨ |z.re| ≤ L-e) at hz
  change ¬(|w.im| < 1 ∧ (L = 0 ∨ |w.re| < L)) at hw
  by_cases hi : |w.im| < 1
  · have hL : L ≠ 0 := fun h => hw ⟨hi, Or.inl h⟩
    have hwr : L ≤ |w.re| := le_of_not_gt (fun h => hw ⟨hi, Or.inr h⟩)
    have hzr := hz.2.resolve_left hL
    linarith [reDiff w z, abs_sub_abs_le_abs_sub w.re z.re, dist_comm w z]
  · linarith [imDiff w z, abs_sub_abs_le_abs_sub w.im z.im, dist_comm w z]

private theorem depthIm {L : ℝ} {z : ℂ} (hz : z ∈ strip L) :
    depth (strip L) z ≤ 1 - |z.im| := by
  have hb : |z.im| < 1 := hz.1
  let w : ℂ := ⟨z.re, if 0 ≤ z.im then 1 else -1⟩
  have hw : w ∈ (strip L)ᶜ := by
    intro h
    have hh : |w.im| < 1 := h.1
    dsimp [w] at hh
    split_ifs at hh <;> norm_num at hh
  apply (infDist_le_dist_of_mem hw).trans
  apply (distUpper z w).trans
  dsimp [w]
  rw [sub_self, abs_zero, zero_add]
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonpos (by linarith [le_abs_self z.im])]
    linarith
  · rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonneg (by linarith [neg_le_abs z.im])]
    linarith

private theorem depthRe {L : ℝ} {z : ℂ} (hL : L ≠ 0) (hz : z ∈ strip L) :
    depth (strip L) z ≤ L - |z.re| := by
  have hb : |z.re| < L := hz.2.resolve_left hL
  have hl : 0 ≤ L := (abs_nonneg _).trans hb.le
  let w : ℂ := ⟨if 0 ≤ z.re then L else -L, z.im⟩
  have hw : w ∈ (strip L)ᶜ := by
    intro h
    have hh := h.2.resolve_left hL
    dsimp [w] at hh
    split_ifs at hh <;> simpa [abs_of_nonneg hl] using hh
  apply (infDist_le_dist_of_mem hw).trans
  apply (distUpper z w).trans
  dsimp [w]
  rw [sub_self, abs_zero, add_zero]
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonpos (by linarith [le_abs_self z.re])]
    linarith
  · rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonneg (by linarith [neg_le_abs z.re])]
    linarith

private def clip (R e x : ℝ) : ℝ := min (R-e) (max (-R+e) x)

private theorem clipBounds {R e x : ℝ} (hx : |x| ≤ R) (he : 0 ≤ e) (hR : e ≤ R) :
    |clip R e x| ≤ R-e ∧ |clip R e x-x| ≤ e := by
  rw [abs_le] at hx
  unfold clip
  constructor
  · rw [abs_le]
    exact ⟨le_min (by linarith) (by linarith [le_max_left (-R+e) x]), min_le_left ..⟩
  · rw [abs_le]
    constructor
    · have h := le_min (show x-e ≤ R-e by linarith)
          (show x-e ≤ max (-R+e) x by linarith [le_max_right (-R+e) x])
      linarith
    · have h := max_le (show -R+e ≤ x+e by linarith) (show x ≤ x+e by linarith)
      linarith [min_le_right (R-e) (max (-R+e) x)]

private theorem coreInside {L e : ℝ} {z : ℂ} (he : 0 < e) (hz : z ∈ core L e) :
    z ∈ strip L := by
  change |z.im| ≤ 1-e ∧ (L = 0 ∨ |z.re| ≤ L-e) at hz
  exact ⟨by linarith [hz.1], hz.2.imp_right (fun h => by linarith)⟩

private theorem stripIC {L : ℝ} (hL : L = 0 ∨ 1 ≤ L) : Corkscrew (strip L) 4 1 := by
  intro q hq r hr hr1
  let e := r/3
  have ep : 0 < e := by positivity
  have e1 : e ≤ 1 := by dsimp [e]; linarith
  have hcore : q ∈ core L 0 := by
    apply closure_minimal (s := strip L) (t := core L 0) _ (coreClosed ..) hq.1
    intro z hz
    exact ⟨by simpa using hz.1.le, hz.2.imp_right (fun h => by simpa using h.le)⟩
  obtain ⟨hi, hid⟩ := clipBounds (by simpa [core] using hcore.1) ep.le e1
  let x := if L = 0 then q.re else clip L e q.re
  let a : ℂ := ⟨x, clip 1 e q.im⟩
  have hare : (L = 0 ∨ |a.re| ≤ L-e) ∧ |a.re-q.re| ≤ e := by
    rcases hL with h | h
    · exact ⟨Or.inl h, by simp [a, x, h, ep.le]⟩
    · have hn : L ≠ 0 := by linarith
      have ht := clipBounds (by simpa using hcore.2.resolve_left hn) ep.le (e1.trans h)
      exact ⟨Or.inr (by simpa [a, x, hn] using ht.1), by simpa [a, x, hn] using ht.2⟩
  have ha : a ∈ core L e := ⟨hi, hare.1⟩
  refine ⟨a, coreInside ep ha, ?_, ?_⟩
  · have h := coreDepth ha
    dsimp [e] at h
    linarith
  · have hd := distUpper a q
    change |a.im - q.im| ≤ e at hid
    dsimp [e] at hid
    have he := hare.2
    dsimp [e] at he
    linarith

private theorem halfBall {L : ℝ} {c : ℂ} (hc : 0 < depth (strip L) c) :
    NTBall (strip L) 4 c (depth (strip L) c / 2) := by
  refine ⟨by positivity, ?_, by linarith, by linarith⟩
  intro w hw
  by_contra hh
  have hd : dist w c < depth (strip L) c / 2 := hw
  have hle : depth (strip L) c ≤ dist c w := infDist_le_dist_of_mem (show w ∈ (strip L)ᶜ from hh)
  linarith [dist_comm w c]

private theorem stripHC (L C : ℝ) : HarnackAt (strip L) 4 C (chainBudget C) := by
  intro x hx y hy ε he hxe hye hxy
  let n := chainBudget C
  have hn : 0 < n := by simp [n, chainBudget]
  have hCn : 2*C < (n : ℝ) := by
    dsimp [n, chainBudget]
    push_cast
    linarith [Nat.le_ceil (2*C)]
  have core_of {z : ℂ} (hz : z ∈ strip L) (hd : ε < depth (strip L) z) : z ∈ core L ε := by
    refine ⟨by linarith [depthIm hz], ?_⟩
    by_cases h : L = 0
    · exact Or.inl h
    · exact Or.inr (by linarith [depthRe h hz])
  let p (i : ℕ) := (1 - (i:ℝ)/n) • x + ((i:ℝ)/n) • y
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have pc (i : ℕ) (hi : i ≤ n) : p i ∈ core L ε := by
    have hir : (i : ℝ) ≤ n := by exact_mod_cast hi
    have hit : (i : ℝ)/n ≤ 1 := (div_le_one hnR).2 hir
    exact coreConvex L ε (core_of hx hxe) (core_of hy hye)
      (by linarith : 0 ≤ 1-(i:ℝ)/n) (by positivity : 0 ≤ (i:ℝ)/n) (by ring)
  have pd (i : ℕ) : dist (p (i+1)) (p i) < ε/2 := by
    have hp : p (i+1) - p i = ((1:ℝ)/n) • (y-x) := by
      simp only [p, Nat.cast_add, Nat.cast_one, add_div]
      module
    rw [dist_eq_norm, hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← dist_eq_norm, dist_comm y x, one_div, inv_mul_eq_div, div_lt_iff₀ hnR]
    nlinarith [mul_lt_mul_of_pos_right hCn he]
  have hwalk (i : ℕ) (hi : i ≤ n) : BallWalk (NTBall (strip L) 4) i x (p i) := by
    induction i with
    | zero => simpa [p] using (BallWalk.nil x : BallWalk (NTBall (strip L) 4) 0 x x)
    | succ i ih =>
      have hi' : i ≤ n := by omega
      have hd := coreDepth (pc i hi')
      have hball := halfBall (he.trans_le hd)
      exact walkAppend (ih hi') (.cons _ _ hball (mem_ball_self hball.1)
        (show dist (p (i+1)) (p i) < _ from (pd i).trans_le (by linarith)) (.nil _))
  have hp : p n = y := by
    dsimp [p]
    rw [div_self hnR.ne', sub_self]
    simp
  exact ⟨n, hn, le_rfl, hp ▸ hwalk n le_rfl⟩

private theorem stripWalkBound {L K : ℝ} (hK : 0 < K) {a b : ℂ} {n : ℕ}
    (h : BallWalk (Rich (strip L) K a b) n a b) : dist a b ≤ 2 * n := by
  have aux {x y : ℂ} {m : ℕ} (hw : BallWalk (Rich (strip L) K a b) m x y) :
      dist x y ≤ 2 * m := by
    induction hw with
    | nil => simp
    | @cons j x u y c r hc hx hu _ ih =>
      have hc' := hc.1
      have hd := depthIm (hc'.2.1 (mem_ball_self hc'.1))
      have hr : r < 1 := by
        linarith [hc'.2.2.1, div_pos hc'.1 hK, abs_nonneg c.im]
      have h₁ : dist x c < r := hx
      have h₂ : dist u c < r := hu
      push_cast
      linarith [dist_triangle_right x u c, dist_triangle x u y]
  exact aux h

private theorem squarePow (k : ℕ) (hk : 4 ≤ k) : (k : ℝ)^2 ≤ (2:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have hh : (4:ℝ) ≤ k := by exact_mod_cast h
    have hp := mul_nonneg (show (0:ℝ) ≤ (k:ℝ)-4 by linarith)
      (show (0:ℝ) ≤ (k:ℝ)+2 by positivity)
    rw [show (2:ℝ)^(k+1) = (2:ℝ)^k*2 from pow_succ 2 k]
    push_cast
    nlinarith

private theorem stripNotStar {L K : ℝ} (hK : 1 ≤ K)
    (hL : L = 0 ∨ (⌈4*K⌉₊ + 5 : ℝ)^2/2 + 1 ≤ L) :
    ¬ Star (strip L) K := by
  let k : ℕ := ⌈4*K⌉₊ + 5
  let d : ℝ := (k:ℝ)^2/2
  have k4 : 4 ≤ k := by dsimp [k]; omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hKL : 4*K < (k:ℝ) := by
    dsimp [k]
    push_cast
    linarith [Nat.le_ceil (4*K)]
  let z : ℂ := d
  have dp : 0 ≤ d := by positivity
  have hc₀ : (0:ℂ) ∈ core L 1 := by
    change |(0:ℝ)| ≤ 1-1 ∧ (L = 0 ∨ |(0:ℝ)| ≤ L-1)
    refine ⟨by norm_num, hL.imp_right ?_⟩
    intro h
    have h' : d+1 ≤ L := by simpa [d, k, Nat.cast_add] using h
    rw [abs_zero]
    linarith
  have hcz : z ∈ core L 1 := by
    change |z.im| ≤ 1-1 ∧ (L = 0 ∨ |z.re| ≤ L-1)
    simp only [z, Complex.ofReal_im, Complex.ofReal_re, abs_zero, sub_self, le_refl,
      true_and, abs_of_nonneg dp]
    exact hL.imp_right (fun h => by
      have h' : d+1 ≤ L := by simpa [d, k, Nat.cast_add] using h
      linarith)
  have hd : dist (0:ℂ) z = d := by
    rw [dist_zero_left]
    simp [z, Complex.norm_real, abs_of_nonneg dp]
  intro hs
  obtain ⟨n, _, hn, hw⟩ := hs 0 (coreInside (by norm_num) hc₀) z
    (coreInside (by norm_num) hcz) (3/4) (by norm_num)
    ((by norm_num : (3:ℝ)/4 < 1).trans_le (coreDepth hc₀))
    ((by norm_num : (3:ℝ)/4 < 1).trans_le (coreDepth hcz))
    k (by omega) (by rw [hd]; dsimp [d]; nlinarith [squarePow k k4, sq_pos_of_pos kp])
  have hbound := stripWalkBound (by linarith : 0 < K) hw
  rw [hd] at hbound
  dsimp [d] at hbound
  nlinarith [mul_lt_mul_of_pos_right hKL kp]

private theorem stripConnected {L : ℝ} (hL : L = 0 ∨ 1 ≤ L) : IsConnected (strip L) := by
  refine (stripConvex L).isConnected ⟨0, ?_⟩
  change |(0:ℝ)| < 1 ∧ (L = 0 ∨ |(0:ℝ)| < L)
  exact ⟨by norm_num, hL.imp_right (fun h => by rw [abs_zero]; linarith)⟩

private theorem squareStar : ∃ K : ℝ, 1 < K ∧ Star (strip 1) K := by
  let N := chainBudget ((8 + 10) * 4)
  let K : ℝ := max (3 * (N : ℝ)) (((4 + 4)^2)^(N + 2))
  have hbudget : 1 ≤ N := by simp [N, chainBudget]
  have hKN : 3 * (N : ℝ) ≤ K := le_max_left ..
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbudget
  refine ⟨K, by linarith, ?_⟩
  apply forward (stripOpen 1) (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (2 : ℝ) ≤ 8) (stripNonempty 1) ?_ (stripIC (Or.inr le_rfl))
    (stripHC 1 ((8 + 10) * 4))
  intro x hx y hy
  have hre : ∀ z ∈ strip 1, |Complex.re z| < 1 := fun z hz => hz.2.resolve_left (by norm_num)
  have h₁ : |x.re - y.re| ≤ |x.re| + |y.re| := by
    simpa [sub_eq_add_neg] using abs_add_le x.re (-y.re)
  have h₂ : |x.im - y.im| ≤ |x.im| + |y.im| := by
    simpa [sub_eq_add_neg] using abs_add_le x.im (-y.im)
  have hxi : |x.im| < 1 := hx.1
  have hyi : |y.im| < 1 := hy.1
  linarith [distUpper x y, hre x hx, hre y hy]

private theorem squareNotIC {K R : ℝ} (hK : 0 < K) (hR : K < R) :
    ¬ Corkscrew (strip 1) K R := by
  have hzero : (0 : ℂ) ∈ strip 1 := by norm_num [strip]
  obtain ⟨q, hq, _⟩ := nearFrontier (stripOpen 1) hzero (by norm_num : (0 : ℝ) < 2)
    ⟨Complex.I, by simp [strip], by norm_num [dist_zero_right]⟩
  intro h
  obtain ⟨a, ha, hd, _⟩ := h q hq ((K + R) / 2) (by linarith) (by linarith)
  have hdepth := depthIm ha
  have hscale := (div_lt_iff₀ hK).1 hd
  have hle := mul_le_mul_of_nonneg_right
    (show depth (strip 1) a ≤ 1 by linarith [abs_nonneg a.im]) hK.le
  linarith

end OMA.S_mo_500004

open OMA.S_mo_500004

theorem OMA.solution : type_of% @OMA.S_mo_500004.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ U M R D N hU hm hr hd hn hdi hi hc
    exact forward hU hm hr hd hn hdi hi hc
  · intro E _ _ U M R p hU hne hp hm _ hs
    exact ⟨corkscrewFullScale hU hne hp hm hs,
      corkscrewWithinDiameter hU hm hs, starHarnack hs⟩
  · intro E _ _ U hU hne hunbounded
    constructor
    · rintro ⟨M, hm, hi, hh⟩
      obtain ⟨N, hN⟩ := hh (12 * M)
      have hA : 1 < (M + 4)^2 := by nlinarith [sq_nonneg M]
      have hpow : (M + 4)^2 ≤ ((M + 4)^2)^(N + 2) := by
        nth_rw 1 [← pow_one ((M + 4)^2)]
        exact pow_le_pow_right₀ hA.le (by omega)
      exact ⟨_, hA.trans_le (hpow.trans (le_max_right ..)), forwardAllScales hU hm hne hi hN⟩
    · rintro ⟨K, hK, hs⟩
      let J := 16 * K * (K + 2)
      have hKJ : K ≤ J := by dsimp [J]; nlinarith [sq_nonneg K]
      have hJ : 1 < J := by dsimp [J]; nlinarith [sq_nonneg K]
      refine ⟨J, hJ, fun R _ => corkscrewWithinDiameter hU hK hs (hunbounded (R / 2)), ?_⟩
      intro C
      obtain ⟨N, hN⟩ := starHarnack hs C
      refine ⟨N, ?_⟩
      intro a ha b hb ε hε hda hdb hab
      obtain ⟨n, hn, hnN, hw⟩ := hN a ha b hb ε hε hda hdb hab
      exact ⟨n, hn, hnN, walkMap hw (fun _ _ => ntMono (by linarith) hKJ)⟩
  · exact ⟨stripOpen 1, stripConnected (Or.inr le_rfl), squareStar,
      fun _ _ hK hR => squareNotIC hK hR⟩
  · intro K hk
    let L := (⌈4*K⌉₊ + 5 : ℝ)^2/2 + 1
    have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
    exact ⟨L, hL, stripOpen L, stripConnected (Or.inr hL), stripIC (Or.inr hL),
      stripHC L, stripNotStar hk (Or.inr le_rfl)⟩
  · exact ⟨stripOpen 0, stripConnected (Or.inl rfl), stripIC (Or.inl rfl), stripHC 0,
      fun K hk => stripNotStar hk (Or.inl rfl)⟩
