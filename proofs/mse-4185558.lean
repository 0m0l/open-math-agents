import OMAStatements.S_mse_4185558
import Mathlib

/-!
Source: https://math.stackexchange.com/questions/4185558

A finite repeating block has only finitely many real roots altogether. If its
limit is outside this set, the intervals eventually exclude the whole set,
after which their common right endpoint is the limit. For the converse,
start with a rational interval isolating the desired root and repeat its
polynomial. For unrestricted real numbers use linear digits and the constant
one to realize any ordinary sequence of bisection directions.
-/

open OMA.S_mse_4185558 Polynomial

private theorem halves (b : Box) :
    b.left.region ⊆ b.region ∧ b.right.region ⊆ b.region := by
  have hl := b.left.lt.le
  have hr := b.right.lt.le
  exact ⟨Set.Icc_subset_Icc le_rfl (by exact_mod_cast hr),
    Set.Icc_subset_Icc (by exact_mod_cast hl) le_rfl⟩

private theorem nested (b : Box) (w : ℕ → Digit) :
    Antitone (fun n => (boxes b w n).region) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [boxes, step]
  split
  · exact (halves _).1
  · exact (halves _).2

private def width (b : Box) : ℝ := (b.hi : ℝ) - b.lo

private theorem width_step (b : Box) (d : Digit) : width (step d b) * 2 = width b := by
  unfold step
  split <;> simp [width, Box.left, Box.right, Box.mid] <;> ring

private theorem small (b : Box) (w : ℕ → Digit) (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n ≥ M, width (boxes b w n) < ε := by
  have scale (n : ℕ) : width (boxes b w n) * 2^n = width b := by
    induction n with
    | zero => simp [boxes]
    | succ n ih =>
      rw [boxes, pow_succ, mul_comm (2^n), ← mul_assoc, width_step, ih]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (width b / ε) (by norm_num : (1:ℝ) < 2)
  let k := max n M
  have hp : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) (le_max_left n M)
  refine ⟨k, le_max_right _ _, ?_⟩
  have h := (div_lt_iff₀ he).mp (hn.trans_le hp)
  have p : (0:ℝ) < 2^k := by positivity
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_right hbad p.le, scale k]

private theorem near {b : Box} {x y ε : ℝ} (hx : x ∈ b.region) (hy : y ∈ b.region)
    (h : width b < ε) : y ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  dsimp [Box.region] at hx hy
  unfold width at h
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem decode (b : Box) (w : ℕ → Digit) : ∃! x : ℝ, Represents b w x := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (boxes b w n).region) (fun n => nested b w (Nat.le_succ n))
    (fun n => Set.nonempty_Icc.mpr (by exact_mod_cast (boxes b w n).lt.le))
    isCompact_Icc (fun _ => isClosed_Icc)
  have hx' : Represents b w x := Set.mem_iInter.mp hx
  refine ⟨x, hx', ?_⟩
  intro y hy
  by_contra h
  obtain ⟨n, _, hn⟩ := small b w 0 (dist_pos.mpr h)
  exact (lt_irrefl _) (Metric.mem_ball.mp (near (hx' n) (hy n) hn))

private theorem box_near (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : Box, x ∈ b.region ∧ b.region ⊆ Metric.ball x ε := by
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show x-ε < x by linarith)
  obtain ⟨c, hxc, hc⟩ := exists_rat_btwn (show x < x+ε by linarith)
  let b : Box := ⟨a, c, by exact_mod_cast hax.trans hxc⟩
  refine ⟨b, ⟨hax.le,hxc.le⟩, ?_⟩
  intro y hy
  change (a : ℝ) ≤ y ∧ y ≤ (c : ℝ) at hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1,hy.2]

private theorem arbitrary (x : ℝ) : ∃ b w, Represents b w x := by
  classical
  obtain ⟨b,hb,_⟩ := box_near x (show (0:ℝ)<1 by norm_num)
  let pick (c : Box) : Digit := if x ≤ (c.mid : ℝ) then ⟨X - C c.lo, X_sub_C_ne_zero _⟩
    else ⟨1, one_ne_zero⟩
  have keep (c : Box) (hx : x ∈ c.region) : x ∈ (step (pick c) c).region := by
    by_cases h : x ≤ (c.mid : ℝ)
    · have hit : hits (pick c) c := by
        refine ⟨(c.lo : ℝ), ?_, le_rfl, ?_⟩
        · simp [pick, h, mem_rootSet, X_sub_C_ne_zero]
        · exact_mod_cast c.left.lt.le
      simpa [step, hit] using (show x ∈ c.left.region from ⟨hx.1,h⟩)
    · have miss : ¬ hits (pick c) c := by
        rintro ⟨y,hy,_⟩
        simp [pick, h] at hy
      simpa [step, miss] using (show x ∈ c.right.region from ⟨(lt_of_not_ge h).le,hx.2⟩)
  let path : ℕ → Box := Nat.rec b (fun _ c => step (pick c) c)
  let w (n : ℕ) := pick (path n)
  have agree (n : ℕ) : boxes b w n = path n := by
    induction n with
    | zero => rfl
    | succ n ih => change step (w n) (boxes b w n) = step (pick (path n)) (path n); rw [ih]
  refine ⟨b,w,fun n => ?_⟩
  rw [agree]
  induction n with
  | zero => exact hb
  | succ n ih => exact keep (path n) ih

private theorem constant_rep {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ b d, Represents b (fun _ => d) x := by
  classical
  obtain ⟨p,hp,hpx⟩ := hx
  let d : Digit := ⟨p,hp⟩
  have hroot : x ∈ p.rootSet ℝ := mem_rootSet.mpr ⟨hp,hpx⟩
  let F := (p.aroots ℝ).toFinset.erase x
  have hxf : x ∈ ((F : Set ℝ)ᶜ) := by simp [F]
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp F.finite_toSet.isClosed.isOpen_compl x hxf
  obtain ⟨b,hb,hsub⟩ := box_near x he
  refine ⟨b,d,fun n => ?_⟩
  induction n with
  | zero => exact hb
  | succ n ih =>
    let c := boxes b (fun _ => d) n
    have sub : c.region ⊆ b.region := nested b (fun _ => d) (Nat.zero_le n)
    by_cases hit : hits d c
    · obtain ⟨y,hy,hyc⟩ := hit
      have hyx : y = x := by
        by_contra hne
        have out := ball (hsub (sub ((halves c).1 hyc)))
        apply out
        exact Finset.mem_erase.mpr ⟨hne, by simpa [rootSet_def, d] using hy⟩
      subst y
      simpa only [boxes, step, if_pos (show hits d c from ⟨x, hroot, hyc⟩), c] using hyc
    · have hi : ¬ x ≤ (c.mid : ℝ) := fun h => hit ⟨x,hroot,ih.1,h⟩
      change x ∈ (step d c).region
      rw [step, if_neg hit]
      exact ⟨(lt_of_not_ge hi).le,ih.2⟩

private theorem periodic_alg {b : Box} {w : ℕ → Digit} {x : ℝ}
    (hp : EventuallyPeriodic w) (hx : Represents b w x) : IsAlgebraic ℚ x := by
  classical
  by_contra nonalg
  obtain ⟨N,k,hk,hw⟩ := hp
  let roots := (Finset.range k).biUnion fun i => ((w (N+i)).val.aroots ℝ).toFinset
  have absent : x ∈ ((roots : Set ℝ)ᶜ) := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact nonalg ⟨_, (w (N+i)).property, (mem_aroots.mp (Multiset.mem_toFinset.mp hi)).2⟩
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp roots.finite_toSet.isClosed.isOpen_compl x absent
  obtain ⟨M,hM,hsmall⟩ := small b w N he
  have rightward (n : ℕ) (hn : M ≤ n) : ¬ hits (w n) (boxes b w n) := by
    rintro ⟨y,hy,hyc⟩
    have hloc := nested b w hn ((halves _).1 hyc)
    have out := ball (near (hx M) hloc hsmall)
    apply out
    have hn' : N + (n-N) = n := by omega
    have hw' : w n = w (N+(n-N)%k) := (congrArg w hn').symm.trans (hw (n-N))
    refine Finset.mem_biUnion.mpr ⟨(n-N)%k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
    rw [← hw']
    simpa [rootSet_def] using hy
  have fixed (j : ℕ) : (boxes b w (M+j)).hi = (boxes b w M).hi := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (step (w (M+j)) (boxes b w (M+j))).hi = _
      rw [step, if_neg (rightward _ (by omega))]
      exact ih
  let q := (boxes b w M).hi
  have hxq : x < (q : ℝ) := lt_of_le_of_ne (hx M).2 (fun h => nonalg (h ▸ isAlgebraic_algebraMap q))
  obtain ⟨n,hn,hnw⟩ := small b w M (sub_pos.mpr hxq)
  have same : (boxes b w n).hi = q := by
    have h := fixed (n-M)
    rwa [Nat.add_sub_of_le hn] at h
  unfold width at hnw
  rw [same] at hnw
  linarith [(hx n).1]

theorem OMA.solution : type_of% @OMA.S_mse_4185558.main := by
  refine ⟨decode, arbitrary, fun x => ?_⟩
  have per (d : Digit) : EventuallyPeriodic (fun _ => d) := ⟨0,1,by decide,fun _ => rfl⟩
  exact ⟨⟨constant_rep, fun ⟨_,d,h⟩ => periodic_alg (per d) h⟩,
    ⟨fun hx => by obtain ⟨b,d,h⟩ := constant_rep hx; exact ⟨b,_,per d,h⟩,
      fun ⟨_,_,hw,h⟩ => periodic_alg hw h⟩⟩
