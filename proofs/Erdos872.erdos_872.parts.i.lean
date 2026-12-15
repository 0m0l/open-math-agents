import FormalConjectures.ErdosProblems.«872»

/-!
# A sublinear upper bound for the Prolonger-first primitive-set game

Shortener takes the smallest legal member of a family of divisors whose
sets of multiples are nested or disjoint. The game invariant bounds the
total number of incidences between claims and these divisors by four
times the board size.

For the converse counting estimate, expose disjoint finite blocks of
primes. Each success produces a new divisor. A nonnegative function
majorizes two to the power minus the number of divisors found, and
its limiting average decreases geometrically with the number of blocks.
All averages below concern fixed finite blocks as the board size grows.
-/

open Finset Erdos872

namespace Erdos872Disproof

noncomputable section

/- Multiples of members of D form a nested or disjoint family. -/

def D (n : ℕ) := (Icc 2 n).filter fun d => n < d * d.minFac

def w (n d : ℕ) := n / d

def h (n y : ℕ) := ((D n).filter fun d => d ∣ y).card

def mults (n d : ℕ) := (Icc 1 n).filter fun y => d ∣ y

lemma card_mults (n d : ℕ) : (mults n d).card = w n d := by
  rw [w, ← Nat.card_multiples']
  congr 1
  ext y
  simp only [mults, mem_filter, mem_Icc, mem_range]
  omega

variable {n d e y : ℕ}

lemma range_D (hd : d ∈ D n) : 2 ≤ d ∧ d ≤ n := mem_Icc.mp (mem_filter.mp hd).1

lemma nested (hlt : d < e) (hd : d ∈ D n) (_he : e ∈ D n)
    (hdy : d ∣ y) (hey : e ∣ y) (hy : 1 ≤ y) (hyn : y ≤ n) : d ∣ e := by
  obtain ⟨k, rfl⟩ := hey
  have hk : k < d.minFac := by
    by_contra! hle
    exact (mem_filter.mp hd).2.not_ge ((Nat.mul_le_mul hlt.le hle).trans hyn)
  exact (Nat.coprime_of_lt_minFac (by rintro rfl; simp at hy) hk).dvd_of_dvd_mul_right hdy

def B (n : ℕ) (A : Finset ℕ) := ∑ d ∈ D n ∩ A, w n d

lemma B_le {A : Finset ℕ} (ha : IsPrimitive n A) : B n A ≤ n := by
  have disj : Set.PairwiseDisjoint (↑(D n ∩ A) : Set ℕ) (mults n) := by
    intro d hd e he hne
    obtain ⟨hd, hda⟩ := mem_inter.mp hd
    obtain ⟨he, hea⟩ := mem_inter.mp he
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyn, hdy⟩ := mem_filter.mp hy
    obtain ⟨h1, h2⟩ := mem_Icc.mp hyn
    have hey := (mem_filter.mp hy').2
    rcases hne.lt_or_gt with hlt | hlt
    · exact ha.2 d hda e hea hne (nested hlt hd he hdy hey h1 h2)
    · exact ha.2 e hea d hda hne.symm (nested hlt he hd hey hdy h1 h2)
  have sub : (D n ∩ A).biUnion (mults n) ⊆ Icc 1 n := by
    intro y hy
    obtain ⟨d, _, hdy⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hdy).1
  simpa [card_biUnion disj, card_mults, Nat.card_Icc, B] using card_le_card sub

lemma weight_half (hlt : d < e) (hde : d ∣ e) : 2 * w n e ≤ w n d := by
  obtain ⟨k, rfl⟩ := hde
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  have hk : 2 ≤ k := by
    by_contra! hlt'
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left d (show k ≤ 1 by omega))
  apply (Nat.le_div_iff_mul_le hd).mpr
  calc
    _ = w n (d*k) * (d * 2) := by ring
    _ ≤ w n (d*k) * (d * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
    _ ≤ n := Nat.div_mul_le_self _ _

lemma chain_weight (F : Finset ℕ) (hne : F.Nonempty)
    (hc : ∀ d ∈ F, ∀ e ∈ F, d < e → d ∣ e) :
    ∑ d ∈ F, w n d ≤ 2 * w n (F.min' hne) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    let a := F.min' hne
    have ha : a ∈ F := min'_mem _ _
    rw [← add_sum_erase F (w n) ha]
    by_cases hne' : (F.erase a).Nonempty
    · let b := (F.erase a).min' hne'
      obtain ⟨hba, hb⟩ := mem_erase.mp (show b ∈ F.erase a from min'_mem _ _)
      have hab : a < b := lt_of_le_of_ne (min'_le _ _ hb) hba.symm
      have hi := ih (F.erase a) (erase_ssubset ha) hne' fun d hd e he =>
        hc d (mem_of_mem_erase hd) e (mem_of_mem_erase he)
      have hw := weight_half (n := n) hab (hc a ha b hb hab)
      change w n a + _ ≤ 2 * w n a
      exact (Nat.add_le_add_left (hi.trans hw) _).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hne', sum_empty]
      change w n a ≤ 2 * w n a
      omega

/- Position bookkeeping and the two turn invariants. -/

open scoped Classical in
def T (n : ℕ) (A : Finset ℕ) := (D n).filter fun d => ∃ y ∈ A, d ∣ y

def W (n : ℕ) (A : Finset ℕ) := ∑ d ∈ T n A, w n d

def avail (n : ℕ) (p : GamePos n) := D n ∩ legalMoves p

def Φ (n : ℕ) (p : GamePos n) := (avail n p).sup (w n)

def Valid (p : GamePos n) : Prop :=
  IsPrimitive n p.claimed ∧ p.pool = Icc 2 n \ p.claimed

/-- On Prolonger's turn we also reserve twice the largest available weight. -/
def Inv (turn : Bool) (p : GamePos n) : Prop :=
  W n p.claimed + (if turn then 2 * Φ n p else 0) ≤ n + 3 * B n p.claimed

variable {p : GamePos n} {x : ℕ}

lemma valid_step (hp : Valid p) (hx : x ∈ legalMoves p) : Valid (applyMove p x) := by
  refine ⟨(mem_legalMoves.mp hx).2, ?_⟩
  ext a
  simp only [applyMove, hp.2, mem_erase, mem_sdiff, mem_insert]
  tauto

lemma phi_step : Φ n (applyMove p x) ≤ Φ n p := by
  apply Finset.sup_le
  intro d hd
  obtain ⟨hd, hleg⟩ := mem_inter.mp hd
  obtain ⟨hpool, ha⟩ := mem_legalMoves.mp hleg
  apply Finset.le_sup (f := w n)
  refine mem_inter.mpr ⟨hd, mem_legalMoves.mpr ⟨mem_of_mem_erase hpool, ?_⟩⟩
  have sub : insert d p.claimed ⊆ insert d (applyMove p x).claimed :=
    insert_subset_insert d (subset_insert x _)
  exact ⟨sub.trans ha.1, fun a h b k => ha.2 a (sub h) b (sub k)⟩

def fresh (n : ℕ) (p : GamePos n) (x : ℕ) :=
  T n (insert x p.claimed) \ T n p.claimed

/-- A divisor first encountered at this move was itself a legal move. -/
lemma fresh_spec (hp : Valid p) (hx : x ∈ legalMoves p) (hfr : d ∈ fresh n p x) :
    d ∈ avail n p ∧ d ∣ x := by
  classical
  obtain ⟨hnew, hold⟩ := mem_sdiff.mp hfr
  obtain ⟨hd, y, hy, hdy⟩ := mem_filter.mp hnew
  have hn : ∀ a ∈ p.claimed, ¬ d ∣ a := fun a ha hda =>
    hold (mem_filter.mpr ⟨hd, a, ha, hda⟩)
  rcases mem_insert.mp hy with rfl | hy
  case inr => exact (hn y hy hdy).elim
  obtain ⟨hpool, ha⟩ := mem_legalMoves.mp hx
  rw [hp.2] at hpool
  have hmem := (mem_filter.mp hd).1
  have hnd : d ∉ p.claimed := fun h => hn d h dvd_rfl
  have hn' : ∀ a ∈ p.claimed, ¬ a ∣ d := by
    intro a hac had
    exact ha.2 a (mem_insert_of_mem hac) y (mem_insert_self _ _)
      (by rintro rfl; exact (mem_sdiff.mp hpool).2 hac) (had.trans hdy)
  have hdp : d ∈ p.pool := by rw [hp.2]; exact mem_sdiff.mpr ⟨hmem, hnd⟩
  refine ⟨mem_inter.mpr ⟨hd, mem_legalMoves.mpr
    ⟨hdp, insert_subset hmem hp.1.1, ?_⟩⟩, hdy⟩
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl | haa <;> rcases mem_insert.mp hb with rfl | hbb
  · exact (hne rfl).elim
  · exact hn _ hbb
  · exact hn' _ haa
  · exact hp.1.2 _ haa _ hbb hne

lemma W_step (p : GamePos n) (x : ℕ) :
    W n (applyMove p x).claimed = (∑ d ∈ fresh n p x, w n d) + W n p.claimed := by
  classical
  symm
  apply sum_sdiff
  intro d hd
  obtain ⟨hd, y, hy, hdy⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, y, mem_insert_of_mem hy, hdy⟩

lemma B_step (p : GamePos n) (x : ℕ) : B n p.claimed ≤ B n (applyMove p x).claimed := by
  apply sum_le_sum_of_subset
  intro d hd
  exact mem_inter.mpr ⟨(mem_inter.mp hd).1, mem_insert_of_mem (mem_inter.mp hd).2⟩

lemma bounds_move (hx : x ∈ legalMoves p) : 1 ≤ x ∧ x ≤ n := by
  have := mem_Icc.mp ((mem_legalMoves.mp hx).2.1 (mem_insert_self x p.claimed))
  omega

lemma prolong (hp : Valid p) (hi : Inv true p) (hx : x ∈ legalMoves p) :
    Inv false (applyMove p x) := by
  have hw : ∑ d ∈ fresh n p x, w n d ≤ 2 * Φ n p := by
    by_cases hf : (fresh n p x).Nonempty
    · have hs := fun d (hd : d ∈ fresh n p x) => fresh_spec hp hx hd
      obtain ⟨h1, h2⟩ := bounds_move hx
      refine (chain_weight _ hf ?_).trans (Nat.mul_le_mul_left 2
        (le_sup (f := w n) (hs _ (min'_mem _ hf)).1))
      intro d hd e he hlt
      exact nested hlt (mem_inter.mp (hs _ hd).1).1 (mem_inter.mp (hs _ he).1).1
        (hs _ hd).2 (hs _ he).2 h1 h2
    · simp [not_nonempty_iff_eq_empty.mp hf]
  have hb := B_step p x
  simp only [Inv, W_step, if_true, Bool.false_eq_true, if_false] at hi ⊢
  omega

lemma shorten (hp : Valid p) (hi : Inv false p) (hm : (legalMoves p).Nonempty) :
    ∃ x ∈ legalMoves p, Inv true (applyMove p x) := by
  simp only [Inv, Bool.false_eq_true, if_false, add_zero] at hi
  by_cases hav : (avail n p).Nonempty
  · let x := (avail n p).min' hav
    have hx : x ∈ avail n p := min'_mem _ _
    obtain ⟨hd, hl⟩ := mem_inter.mp hx
    have hmin : ∀ d ∈ avail n p, x ≤ d := fun d h => min'_le _ d h
    have hphi : Φ n (applyMove p x) ≤ w n x := by
      apply phi_step.trans
      apply Finset.sup_le
      intro d h
      exact Nat.div_le_div_left (hmin d h) (bounds_move hl).1
    have hf : ∑ d ∈ fresh n p x, w n d ≤ w n x := by
      rw [sum_eq_single x]
      · intro d h ne
        obtain ⟨ha, hdx⟩ := fresh_spec hp hl h
        exact (ne (le_antisymm (Nat.le_of_dvd (bounds_move hl).1 hdx) (hmin d ha))).elim
      · intro h
        exfalso
        apply h
        classical
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hd, x, mem_insert_self _ _, dvd_rfl⟩, ?_⟩
        obtain ⟨hpool, ha⟩ := mem_legalMoves.mp hl
        rw [hp.2] at hpool
        intro ht
        obtain ⟨_, y, hy, hxy⟩ := mem_filter.mp ht
        exact ha.2 x (mem_insert_self _ _) y (mem_insert_of_mem hy)
          (by rintro rfl; exact (mem_sdiff.mp hpool).2 hy) hxy
    have hb : B n (applyMove p x).claimed = w n x + B n p.claimed := by
      have hh := (mem_legalMoves.mp hl).1
      rw [hp.2] at hh
      have he : D n ∩ (applyMove p x).claimed = insert x (D n ∩ p.claimed) := by
        ext a
        by_cases he : a = x <;> simp [he, hd, applyMove]
      rw [B, he, sum_insert (fun h => (mem_sdiff.mp hh).2 (mem_inter.mp h).2)]
      rfl
    refine ⟨x, hl, ?_⟩
    rw [Inv, W_step, hb, if_pos rfl]
    omega
  · obtain ⟨x, hx⟩ := hm
    have hf : fresh n p x = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hav ⟨_, (fresh_spec hp hx h).1⟩
    have hphi := phi_step (p := p) (x := x)
    have hz : Φ n p = 0 := by simp [Φ, not_nonempty_iff_eq_empty.mp hav]
    have hb := B_step p x
    refine ⟨x, hx, ?_⟩
    rw [Inv, W_step, hf, sum_empty, if_pos rfl]
    omega

lemma incidence {A : Finset ℕ} (ha : IsPrimitive n A) : ∑ y ∈ A, h n y ≤ W n A := by
  classical
  have hh (y : ℕ) (hy : y ∈ A) :
      h n y = ∑ d ∈ T n A, if d ∣ y then 1 else 0 := by
    have eq : (D n).filter (fun d => d ∣ y) = (T n A).filter (fun d => d ∣ y) := by
      ext d
      simp only [T, mem_filter]
      exact ⟨fun ⟨hd, hdy⟩ => ⟨⟨hd, y, hy, hdy⟩, hdy⟩, fun H => ⟨H.1.1, H.2⟩⟩
    rw [h, eq, ← sum_filter]
    simp
  rw [sum_congr rfl hh, sum_comm]
  apply sum_le_sum
  intro d _
  rw [← sum_filter, ← card_mults, sum_const, smul_eq_mul, mul_one]
  apply card_le_card
  intro y hy
  obtain ⟨hy, hdy⟩ := mem_filter.mp hy
  have := mem_Icc.mp (ha.1 hy)
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hdy⟩

lemma claimed_bound (K : ℕ) {turn : Bool} (hp : Valid p) (hi : Inv turn p) :
    K * p.claimed.card ≤ K * ((Icc 1 n).filter fun y => h n y < K).card + 4 * n := by
  have hw := incidence hp.1
  have hb := B_le hp.1
  unfold Inv at hi
  let E := (Icc 1 n).filter fun y => h n y < K
  calc
    _ = ∑ _y ∈ p.claimed, K := by simp [mul_comm]
    _ ≤ ∑ y ∈ p.claimed, ((if y ∈ E then K else 0) + h n y) := by
      apply sum_le_sum
      intro y hy
      have := mem_Icc.mp (hp.1.1 hy)
      have hym : y ∈ Icc 1 n := mem_Icc.mpr (by omega)
      simp only [E, mem_filter, hym, true_and]
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
      have hh := Nat.mul_le_mul_left K (card_le_card
        (show p.claimed.filter (fun y => y ∈ E) ⊆ E from fun _ h => (mem_filter.mp h).2))
      change _ ≤ K * E.card + _
      omega

lemma aux_bound (K fuel : ℕ) (turn : Bool) (p : GamePos n) (hp : Valid p) (hi : Inv turn p) :
    K * gameValueAux fuel turn p ≤ K * ((Icc 1 n).filter fun y => h n y < K).card + 4 * n := by
  induction fuel generalizing turn p with
  | zero => exact claimed_bound K hp hi
  | succ fuel ih =>
    simp only [gameValueAux]
    split_ifs with hm ht
    · subst turn
      let f := fun x => gameValueAux fuel false (applyMove p x)
      obtain ⟨x, hx, he⟩ := mem_image.mp (max'_mem _ (hm.image f))
      change K * ((legalMoves p).image f).max' (hm.image f) ≤ _
      rw [← he]
      exact ih false _ (valid_step hp hx) (prolong hp hi hx)
    · have ht' : turn = false := by cases turn <;> simp_all only [not_true_eq_false]
      subst turn
      obtain ⟨x, hx, hi'⟩ := shorten hp hi hm
      exact (Nat.mul_le_mul_left K (min'_le _ _ (mem_image_of_mem _ hx))).trans
        (ih true _ (valid_step hp hx) hi')
    · exact claimed_bound K hp hi

theorem game_length_bound (n K : ℕ) (_hK : 2 ≤ K) :
    K * Erdos872.L n ≤ K * ((Finset.Icc 1 n).filter (fun y => h n y < K)).card + 4 * n := by
  apply aux_bound K _ true (startPos n)
  · simp [Valid, startPos, IsPrimitive]
  · have hphi : Φ n (startPos n) ≤ n / 2 := by
      apply Finset.sup_le
      intro d hd
      exact Nat.div_le_div_left (range_D (mem_inter.mp hd).1).1 (by decide)
    have hw : W n (startPos n).claimed = 0 := by simp [W, T, startPos]
    rw [Inv, hw, if_pos rfl]
    omega

/- The mean is tracked also on multiples of every integer avoiding the primes
already used. Adding a prime then needs just the coprime product identity. -/

open Filter
open scoped Topology

def Mean (S : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → (∀ p ∈ S, p.Prime → ¬p ∣ a) →
    Tendsto (fun n : ℕ => (∑ y ∈ Icc 1 n, if a ∣ y then f y else 0) / n)
      atTop (𝓝 (c / a))

variable {S U : Finset ℕ} {f g : ℕ → ℝ} {c r : ℝ}

lemma Mean.one (S : Finset ℕ) : Mean S (fun _ => 1) 1 := by
  intro a ha _
  have hh := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (tendsto_mod_div_atTop_nhds_zero_nat ha)).div_const (a : ℝ)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have eq : ((Icc 1 n).filter (fun y => a ∣ y)).card = n / a := by
    rw [← Nat.card_multiples']
    congr 1
    ext y
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [eq]
  have hm : (↑(n % a) : ℝ) + a * ↑(n / a) = n := by exact_mod_cast Nat.mod_add_div n a
  field_simp
  nlinarith

lemma Mean.mono (hf : Mean S f c) (hs : S ⊆ U) : Mean U f c :=
  fun a ha h => hf a ha fun p hp => h p (hs hp)

lemma Mean.sub (hf : Mean S f c) (hg : Mean S g r) :
    Mean S (fun y => f y - g y) (c - r) := by
  intro a ha h
  have splitSub (P : Prop) [Decidable P] (u v : ℝ) :
      (if P then u - v else 0) = (if P then u else 0) - (if P then v else 0) := by split <;> simp
  simpa only [splitSub, sum_sub_distrib, sub_div] using (hf a ha h).sub (hg a ha h)

lemma Mean.scale (hf : Mean S f c) (k : ℝ) : Mean S (fun y => k * f y) (k * c) := by
  intro a ha h
  simpa only [← mul_ite_zero, ← mul_sum, mul_div_assoc] using (hf a ha h).const_mul k

lemma Mean.sum (V : Finset ℕ) (F : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hf : ∀ p ∈ V, Mean S (F p) (C p)) :
    Mean S (fun y => ∑ p ∈ V, F p y) (∑ p ∈ V, C p) := by
  intro a ha h
  have sd (b : ℝ) (F : ℕ → ℝ) : (∑ p ∈ V, F p) / b = ∑ p ∈ V, F p / b := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sd]
  refine (tendsto_finsetSum V (fun p hp => hf p hp a ha h)).congr ?_
  intro n
  rw [← sd, sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases hd : a ∣ y <;> simp [hd]

def hit (p : ℕ) (f : ℕ → ℝ) (y : ℕ) := if p ∣ y then f y else 0

lemma Mean.hit_prime {p : ℕ} (hf : Mean S f c) (hp : p.Prime) (hn : p ∉ S) :
    Mean (insert p S) (hit p f) (c / p) := by
  intro a ha h
  have hc := hp.coprime_iff_not_dvd.mpr (h p (mem_insert_self _ _) hp)
  have hh : ∀ q ∈ S, q.Prime → ¬q ∣ p * a := by
    intro q hq hq' hdiv
    have hqa := h q (mem_insert_of_mem hq) hq'
    rcases hq'.dvd_mul.mp hdiv with hqp | hqa'
    · exact hn (((Nat.dvd_prime hp).mp hqp).resolve_left hq'.ne_one ▸ hq)
    · exact hqa hqa'
  rw [div_div, ← Nat.cast_mul]
  refine (hf (p * a) (Nat.mul_pos hp.pos ha) hh).congr ?_
  intro n
  congr 1
  apply sum_congr rfl
  intro y _
  have he : p * a ∣ y ↔ a ∣ y ∧ p ∣ y :=
    ⟨fun h => ⟨dvd_of_mul_left_dvd h, dvd_of_mul_right_dvd h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  simp [he, hit, ite_and]

def avoid (U : Finset ℕ) (f : ℕ → ℝ) (y : ℕ) :=
  if ∀ p ∈ U, ¬p ∣ y then f y else 0

def sieve (U : Finset ℕ) := ∏ p ∈ U, (1 - 1 / (p : ℝ))

lemma Mean.avoid_primes (hf : Mean S f c) (hu : ∀ p ∈ U, Nat.Prime p)
    (hs : ∀ p ∈ U, p ∉ S) :
    Mean (U ∪ S) (avoid U f) (c * sieve U) := by
  induction U using Finset.induction_on with
  | empty =>
    have he : avoid ∅ f = f := by ext; simp [avoid]
    simpa [he, sieve] using hf
  | @insert p U hn ih =>
    have hi := ih (fun q h => hu q (mem_insert_of_mem h))
      (fun q h => hs q (mem_insert_of_mem h))
    have hm := hi.hit_prime (hu p (mem_insert_self _ _))
      (by simp [hn, hs p (mem_insert_self _ _)])
    have he : avoid (insert p U) f = fun y => avoid U f y - hit p (avoid U f) y := by
      ext y
      by_cases hp : p ∣ y <;> simp [avoid, hit, hp]
    rw [he, insert_union, show c * sieve (insert p U) = c * sieve U - c * sieve U / p by
      rw [sieve, prod_insert hn, sieve]; ring]
    exact (hi.mono (subset_insert _ _)).sub hm

def logSum (U : Finset ℕ) := ∑ p ∈ U, Real.log p / p

def logs (U : Finset ℕ) (y : ℕ) :=
  ∑ p ∈ U, if p ∣ y then Real.log p else 0

lemma Mean.logs_mul (hf : Mean S f c) (hu : ∀ p ∈ U, Nat.Prime p)
    (hs : ∀ p ∈ U, p ∉ S) :
    Mean (U ∪ S) (fun y => logs U y * f y) (logSum U * c) := by
  have hm : ∀ p ∈ U, Mean (U ∪ S) (fun y => Real.log p * hit p f y) (Real.log p * (c / p)) :=
    fun p hp => ((hf.hit_prime (hu p hp) (hs p hp)).scale _).mono
      (insert_subset (mem_union_left _ hp) subset_union_right)
  have hfm := Mean.sum U (fun p y => Real.log p * hit p f y) (fun p => Real.log p * (c / p)) hm
  have he : (fun y => logs U y * f y) = fun y => ∑ p ∈ U, Real.log p * hit p f y := by
    ext y
    simp [logs, sum_mul, hit, ite_mul, mul_ite]
  rw [he, logSum, sum_mul]
  convert hfm using 1
  apply sum_congr rfl
  intro p _
  ring

/- A logarithmically weighted bound from counting prime factors of each integer. -/

lemma logs_eq (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) (y : ℕ) :
    logs U y = Real.log (↑(∏ p ∈ U.filter (fun p => p ∣ y), p) : ℝ) := by
  rw [logs, ← sum_filter, Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hu p (mem_filter.mp hp).1).ne_zero

lemma logs_nonneg (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) (y : ℕ) :
    0 ≤ logs U y := by
  apply sum_nonneg
  intro p hp
  split
  · exact Real.log_nonneg (by exact_mod_cast (hu p hp).one_lt.le)
  · exact le_rfl

lemma logs_le (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) (hy : 1 ≤ y) (hyn : y ≤ n) :
    logs U y ≤ Real.log n := by
  have sub : U.filter (fun p => p ∣ y) ⊆ y.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨hu p (mem_filter.mp hp).1, (mem_filter.mp hp).2, by omega⟩
  have hd := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd y)
  have hpos : 0 < ∏ p ∈ U.filter (fun p => p ∣ y), p :=
    prod_pos fun p hp => (hu p (mem_filter.mp hp).1).pos
  rw [logs_eq U hu]
  exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hy hd).trans hyn)

lemma logSum_le (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) (hn : 0 < n)
    (hb : ∀ p ∈ U, p ≤ n) : logSum U ≤ 2 * Real.log n := by
  have hsum : ∑ y ∈ Icc 1 n, logs U y ≤ (n : ℝ) * Real.log n := by
    simpa [Nat.card_Icc] using sum_le_sum
      (s := Icc 1 n) (g := fun _ => Real.log n)
      (fun y hy => logs_le U hu (mem_Icc.mp hy).1 (mem_Icc.mp hy).2)
  unfold logs at hsum
  rw [sum_comm] at hsum
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [logSum, mul_sum, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hpos := (hu p hp).pos
  have hm : ((Icc 1 n).filter fun y => p ∣ y).card = n / p := by
    rw [← Nat.card_multiples']
    congr 1
    ext y
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  have hn' : n ≤ 2 * (n / p) * p := by
    have hl := Nat.div_add_mod n p
    have hlt := Nat.mod_lt n hpos
    have h1 := Nat.mul_le_mul_left p ((Nat.le_div_iff_mul_le hpos).mpr
      (show 1 * p ≤ n by simpa using hb p hp))
    nlinarith
  rw [← sum_filter, sum_const, nsmul_eq_mul, hm]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hu p hp).one_lt.le)
  have hr : (n : ℝ) ≤ 2 * ↑(n / p) * (p : ℝ) := by exact_mod_cast hn'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr hlog]

lemma prime_frac {p : ℕ} (hp : p.Prime) :
    0 < 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h2⟩

lemma sieve_log (hu : ∀ p ∈ U, Nat.Prime p) :
    0 < sieve U ∧ Real.log (sieve U) = ∑ p ∈ U, Real.log (1 - 1 / (p : ℝ)) := by
  have hp (p : ℕ) (h : p ∈ U) : 0 < 1 - 1 / (p : ℝ) := by
    linarith [(prime_frac (hu p h)).2]
  exact ⟨prod_pos hp, Real.log_prod (fun p h => (hp p h).ne')⟩

lemma sieve_upper (hu : ∀ p ∈ U, Nat.Prime p)
    (h : 1 / 2 ≤ ∑ p ∈ U, 1 / (p : ℝ)) : sieve U ≤ 2 / 3 := by
  obtain ⟨hpos, he⟩ := sieve_log hu
  have hl : Real.log (sieve U) ≤ -(∑ p ∈ U, 1 / (p : ℝ)) := by
    rw [he, ← sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    have := (prime_frac (hu p hp)).2
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (p : ℝ) by linarith)]
  have hl' := Real.one_sub_inv_le_log_of_pos hpos
  have hi : 3 / 2 ≤ (sieve U)⁻¹ := by linarith
  rw [← one_div, le_div_iff₀ hpos] at hi
  linarith

lemma sieve_lower (hu : ∀ p ∈ U, Nat.Prime p)
    (h : ∑ p ∈ U, 1 / (p : ℝ) ≤ 28) : Real.exp (-56) ≤ sieve U := by
  obtain ⟨hpos, he⟩ := sieve_log hu
  rw [← Real.le_log_iff_exp_le hpos, he]
  have hsum : (-2 : ℝ) * (∑ p ∈ U, 1 / (p : ℝ)) ≤
      ∑ p ∈ U, Real.log (1 - 1 / (p : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h0, h1⟩ := prime_frac (hu p hp)
    have h2 : 0 < 1 - 1 / (p : ℝ) := by linarith
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos h2)
    have hi : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 2 * (1 / (p : ℝ)) := by
      rw [← one_div, div_le_iff₀ h2]
      nlinarith
    linarith
  linarith

def primes (m : ℕ) := m.succ.primesBelow

lemma mem_primes {p m : ℕ} : p ∈ primes m ↔ Nat.Prime p ∧ p ≤ m := by
  simp [primes, Nat.primesBelow, and_comm]

def block (m x : ℕ) := primes x \ primes m

lemma mem_block {p m x : ℕ} : p ∈ block m x ↔ Nat.Prime p ∧ m < p ∧ p ≤ x := by
  rw [block, Finset.mem_sdiff, mem_primes, mem_primes]
  grind

lemma block_prime {m x : ℕ} : ∀ p ∈ block m x, Nat.Prime p :=
  fun _ hp => (mem_block.mp hp).1

lemma gap_bound {x : ℕ} (hx : 2 ≤ x) : Real.exp (-56) ≤ sieve (block x (x ^ 14)) := by
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have hxl := Real.log_pos hx'
  apply sieve_lower block_prime
  apply le_of_mul_le_mul_left _ hxl
  rw [mul_sum]
  refine le_trans (b := logSum (block x (x ^ 14))) ?_ ?_
  · apply sum_le_sum
    intro p hp
    have h := (mem_block.mp hp).2.1
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast h.le)) (by positivity)
  · have hl := logSum_le (block x (x ^ 14)) block_prime
      (show 0 < x ^ 14 by positivity) (fun _ hp => (mem_block.mp hp).2.2)
    rw [Nat.cast_pow, Real.log_pow] at hl
    norm_num at hl
    linarith

lemma exists_block (m L : ℕ) : ∃ x ≥ L, sieve (block m x) ≤ 2 / 3 := by
  let k := m + 1
  let t := 4 ^ (k.primesBelow.card + 1)
  refine ⟨max L t, le_max_left _ _, sieve_upper block_prime ?_⟩
  refine (one_half_le_sum_primes_ge_one_div k).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  change block m t ⊆ block m (max L t)
  intro p hp
  obtain ⟨hp, h1, h2⟩ := mem_block.mp hp
  exact mem_block.mpr ⟨hp, h1, h2.trans (le_max_right _ _)⟩

/- A successful block yields a new divisor whose complementary factor exceeds m. -/

/-- Divisors already accounted for at cutoff m, classified by their cofactors. -/
def cuts (n m y : ℕ) := (D n).filter fun d => d ∣ y ∧ y ≤ m * d

lemma cuts_mono {m t : ℕ} (hm : m ≤ t) : cuts n m y ⊆ cuts n t y := by
  intro d hd
  obtain ⟨hd, hd', hy⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, hd', hy.trans (Nat.mul_le_mul_right d hm)⟩

def rootProd (m : ℕ) := ∏ p ∈ primes m, p

def Regular (K y : ℕ) : Prop := ∃ a b : ℕ, b ^ 2 * a = y ∧ Squarefree a ∧ b ≤ K

lemma small_product {m x a b : ℕ} (he : b ^ 2 * a = y)
    (hl : logs (block m x) y ≤ 12 * Real.log x) (hx : 2 ≤ x) :
    (∏ p ∈ a.primeFactors.filter (fun p => p ≤ x), p) ≤ rootProd m * x ^ 12 := by
  let R := (block m x).filter fun p => p ∣ y
  have hR : ∀ p ∈ R, Nat.Prime p := fun _ hp => block_prime _ (mem_filter.mp hp).1
  have hpos : 0 < ∏ p ∈ R, p := prod_pos fun p hp => (hR p hp).pos
  have hr : (∏ p ∈ R, p) ≤ x ^ 12 := by
    rw [logs_eq _ block_prime] at hl
    have hle : Real.log (↑(∏ p ∈ R, p) : ℝ) ≤ Real.log (↑(x ^ 12 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      exact hl
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hle
  have dis : Disjoint (primes m) R := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp (mem_filter.mp hp').1).2 hp
  have sub : a.primeFactors.filter (fun p => p ≤ x) ⊆ primes m ∪ R := by
    intro p hp
    obtain ⟨ha, hp⟩ := mem_filter.mp hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp ha
    by_cases h : p ≤ m
    · exact mem_union_left _ (mem_primes.mpr ⟨hpr, h⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_block.mpr ⟨hpr, by omega, hp⟩, he ▸ dvd_mul_of_dvd_right hd _⟩)
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub
  rw [prod_union dis] at hd
  have hp : 0 < rootProd m := prod_pos fun _ h => (mem_primes.mp h).1.pos
  exact (Nat.le_of_dvd (Nat.mul_pos hp hpos) hd).trans (Nat.mul_le_mul_left _ hr)

lemma large_prime {a x d p : ℕ}
    (hd : d = ∏ q ∈ a.primeFactors.filter (fun q => ¬q ≤ x), q)
    (hp : p.Prime) (hpd : p ∣ d) : x < p := by
  rw [hd, hp.prime.dvd_finsetProd_iff (fun q => q)] at hpd
  obtain ⟨q, hq, hdq⟩ := hpd
  obtain ⟨hq, hlt⟩ := mem_filter.mp hq
  have he := ((Nat.dvd_prime (Nat.mem_primeFactors.mp hq).1).mp hdq).resolve_left hp.ne_one
  omega

lemma cut_gain {m x K : ℕ} (hk : 2 ≤ K) (hx : K ≤ x)
    (hx' : K ^ 2 * rootProd m ≤ x) (hy : y ≤ n) (hyn : n ≤ K * y)
    (hyx : x ^ 14 < y) (hreg : Regular K y)
    (hl : logs (block m x) y ≤ 12 * Real.log x)
    (hh : ¬∀ p ∈ block m x, ¬p ∣ y)
    (hg : ∀ p ∈ block x (x ^ 14), ¬p ∣ y) :
    (cuts n m y).card < (cuts n (x ^ 14) y).card := by
  obtain ⟨a, b, he, hsf, hb⟩ := hreg
  let d := ∏ q ∈ a.primeFactors.filter (fun q => ¬q ≤ x), q
  let u := b ^ 2 * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ x), p
  have hu : u * d = y := by
    unfold u d
    rw [mul_assoc, prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hsf, he]
  have hu' : u ≤ x ^ 13 := calc
    _ ≤ K ^ 2 * (rootProd m * x ^ 12) := Nat.mul_le_mul (Nat.pow_le_pow_left hb 2)
      (small_product he hl (hk.trans hx))
    _ ≤ x ^ 13 := by rw [← mul_assoc, pow_succ' x 12]; exact Nat.mul_le_mul_right _ hx'
  have hku : K * u ≤ x ^ 14 := by
    rw [pow_succ' x 13]
    exact Nat.mul_le_mul hx hu'
  have hup : u ≤ x ^ 14 :=
    le_trans (by simpa using Nat.mul_le_mul_right u (show 1 ≤ K by omega)) hku
  have hd : 2 ≤ d := by
    by_contra! h
    have := Nat.mul_le_mul_left u (show d ≤ 1 by omega)
    rw [mul_one, hu] at this
    omega
  have hdy : d ∣ y := ⟨u, by rw [mul_comm, hu]⟩
  have hmin := Nat.minFac_prime (show d ≠ 1 by omega)
  have hgt : x ^ 14 < d.minFac := by
    by_contra! h
    exact hg _ (mem_block.mpr ⟨hmin, large_prime (a := a) rfl hmin (Nat.minFac_dvd d), h⟩)
      ((Nat.minFac_dvd d).trans hdy)
  have hn : n < d * d.minFac := calc
    n ≤ K * (u * d) := by rwa [hu]
    _ = d * (K * u) := by ring
    _ < d * d.minFac := Nat.mul_lt_mul_of_pos_left (hku.trans_lt hgt) (by omega)
  push Not at hh
  obtain ⟨p, hp, hpy⟩ := hh
  obtain ⟨hpr, hpm, hpx⟩ := mem_block.mp hp
  have hpu : p ∣ u := by
    rw [← hu] at hpy
    exact (hpr.dvd_mul.mp hpy).resolve_right fun hpd =>
      hpx.not_gt (large_prime (a := a) rfl hpr hpd)
  have hmu : m < u := hpm.trans_le (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hu; omega)) hpu)
  have hnew : d ∈ cuts n (x ^ 14) y := by
    have hd' : d ≤ n := (Nat.le_of_dvd (by omega) hdy).trans hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hd'⟩, hn⟩, hdy,
      by rw [← hu]; exact Nat.mul_le_mul_right _ hup⟩
  apply card_lt_card
  refine ⟨cuts_mono (hmu.le.trans hup), fun h => ?_⟩
  have hle := (mem_filter.mp (h hnew)).2.2
  rw [← hu] at hle
  exact (Nat.mul_lt_mul_of_pos_right hmu (by omega : 0 < d)).not_ge hle

/- The score can be negative, is at most one, and can be positive only
on a success. Its mean, even weighted by any earlier f, is bounded below. -/

/-- The first part of the block must contain a prime factor, and the gap
up to the next cutoff must contain none. The logarithm term penalizes
large products in the first part. -/
def score (m x : ℕ) (f : ℕ → ℝ) :=
  avoid (block x (x ^ 14)) (fun y => f y - avoid (block m x) f y -
    (12 * Real.log x)⁻¹ * (logs (block m x) y * f y))

def advance (m x : ℕ) (f : ℕ → ℝ) (y : ℕ) := f y - (1 / 2) * score m x f y

def decay : ℝ := 1 - Real.exp (-56) / 12

lemma decay_mem : 0 < decay ∧ decay < 1 := by
  unfold decay
  have := Real.exp_le_one_iff.mpr (show (-56 : ℝ) ≤ 0 by norm_num)
  constructor <;> linarith [Real.exp_pos (-56)]

lemma mean_block {m x : ℕ} (hm : m ≤ x) (hf : Mean (primes m) f c) :
    Mean (primes x) (avoid (block m x) f) (c * sieve (block m x)) ∧
    Mean (primes x) (fun y => logs (block m x) y * f y) (logSum (block m x) * c) := by
  have hn : ∀ p ∈ block m x, p ∉ primes m := fun _ hp => (mem_sdiff.mp hp).2
  have he : block m x ∪ primes m = primes x := sdiff_union_of_subset (by
    intro p hp
    exact mem_primes.mpr ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.trans hm⟩)
  rw [← he]
  exact ⟨hf.avoid_primes block_prime hn, hf.logs_mul block_prime hn⟩

lemma advance_mean {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) (hf : Mean (primes m) f c)
    (hc : 0 ≤ c) (hs : sieve (block m x) ≤ 2 / 3) :
    ∃ r, Mean (primes (x ^ 14)) (advance m x f) r ∧ r ≤ decay * c := by
  have hxx : x ≤ x ^ 14 := Nat.le_self_pow (by decide) _
  have sub {a b : ℕ} (h : a ≤ b) : primes a ⊆ primes b := by
    intro p hp
    exact mem_primes.mpr ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.trans h⟩
  obtain ⟨ha, hb⟩ := mean_block hm hf
  have hd := ((hf.mono (sub hm)).sub ha).sub (hb.scale (12 * Real.log x)⁻¹)
  have hg := (mean_block hxx hd).1
  refine ⟨_, (hf.mono (sub (hm.trans hxx))).sub (hg.scale (1 / 2)), ?_⟩
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hl := logSum_le (block m x) block_prime (show 0 < x by omega)
    (fun _ hp => (mem_block.mp hp).2.2)
  have hw : (12 * Real.log x)⁻¹ * (logSum (block m x) * c) ≤ c / 6 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl hc]
  have hu : c / 6 ≤ c - c * sieve (block m x) -
      (12 * Real.log x)⁻¹ * (logSum (block m x) * c) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hc]
  have hh := mul_le_mul hu (gap_bound hx) (Real.exp_pos _).le
    (by linarith : 0 ≤ c - c * sieve (block m x) -
      (12 * Real.log x)⁻¹ * (logSum (block m x) * c))
  unfold decay
  linarith

lemma score_le {m x : ℕ} (hx : 2 ≤ x) (hf : 0 ≤ f y) : score m x f y ≤ f y := by
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hl : 0 ≤ logs (block m x) y := logs_nonneg _ block_prime _
  have hw : 0 ≤ (12 * Real.log x)⁻¹ * (logs (block m x) y * f y) := by positivity
  simp only [score, avoid]
  split_ifs <;> linarith

lemma score_pos {m x K : ℕ} (hk : 2 ≤ K) (hx : K ≤ x)
    (hx' : K ^ 2 * rootProd m ≤ x) (hy : y ≤ n) (hyn : n ≤ K * y)
    (hyx : x ^ 14 < y) (hreg : Regular K y) (hf : 0 ≤ f y) (hs : 0 < score m x f y) :
    (cuts n m y).card < (cuts n (x ^ 14) y).card := by
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hl : 0 ≤ logs (block m x) y := logs_nonneg _ block_prime _
  have hw : 0 ≤ (12 * Real.log x)⁻¹ * (logs (block m x) y * f y) := by positivity
  simp only [score, avoid] at hs
  split_ifs at hs with hg hh
  · linarith
  · refine cut_gain hk hx hx' hy hyn hyx hreg ?_ hh hg
    by_contra! h
    have he : f y ≤ (12 * Real.log x)⁻¹ * (logs (block m x) y * f y) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right h.le hf
    linarith
  · linarith

lemma Mean.limit (hf : Mean S f c) :
    Tendsto (fun n : ℕ => (∑ y ∈ Icc 1 n, f y) / n) atTop (𝓝 c) := by
  simpa using hf 1 (by decide) (fun _ _ hp => hp.not_dvd_one)

lemma Mean.nonneg (hf : Mean S f c) (h : ∀ y, 0 ≤ f y) : 0 ≤ c :=
  ge_of_tendsto hf.limit (Eventually.of_forall fun _ =>
    div_nonneg (sum_nonneg fun y _ => h y) (by positivity))

/-- Each step decreases the mean by a fixed fraction. Pointwise the
weight can decrease only when the number of cuts increases, and in
that case at least half the weight remains. -/
lemma iterate_blocks (K : ℕ) (hk : 2 ≤ K) (j : ℕ) :
    ∃ (m : ℕ) (f : ℕ → ℝ) (c : ℝ), Mean (primes m) f c ∧ c ≤ decay ^ j ∧
      (∀ y, 0 ≤ f y) ∧ ∀ n y, y ≤ n → n ≤ K * y → m < y → Regular K y →
        1 ≤ (2 : ℝ) ^ (cuts n m y).card * f y := by
  induction j with
  | zero =>
    refine ⟨0, fun _ => 1, 1, Mean.one _, by simp, fun _ => le_rfl.trans zero_le_one, ?_⟩
    intros
    rw [mul_one]
    exact one_le_pow₀ (by norm_num)
  | succ j ih =>
    obtain ⟨m, f, c, hf, hc, hpos, hcuts⟩ := ih
    obtain ⟨x, hx, hs⟩ := exists_block m (m + K + K ^ 2 * rootProd m)
    have hx2 : 2 ≤ x := by omega
    have hmx : m ≤ x := by omega
    have hm : m ≤ x ^ 14 := hmx.trans (Nat.le_self_pow (by decide) _)
    obtain ⟨r, hr, hr'⟩ := advance_mean hmx hx2 hf (hf.nonneg hpos) hs
    have ha (y : ℕ) : f y ≤ 2 * advance m x f y := by
      unfold advance
      linarith [score_le (m := m) hx2 (hpos y)]
    have hb (y : ℕ) : 0 ≤ advance m x f y := by linarith [ha y, hpos y]
    refine ⟨x ^ 14, _, _, hr, hr'.trans ?_, hb, ?_⟩
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hc decay_mem.1.le
    intro n y hy hyn hyx hreg
    apply (hcuts n y hy hyn (hm.trans_lt hyx) hreg).trans
    by_cases h : 0 < score m x f y
    · have hg := score_pos hk (by omega : K ≤ x) (by omega) hy hyn hyx hreg (hpos y) h
      calc
        _ ≤ (2 : ℝ) ^ (cuts n m y).card * (2 * advance m x f y) :=
          mul_le_mul_of_nonneg_left (ha y) (by positivity)
        _ = (2 : ℝ) ^ ((cuts n m y).card + 1) * advance m x f y := by rw [pow_succ, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hg) (hb y)
    · exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_card (cuts_mono hm)))
        (by unfold advance; linarith) (hpos y) (by positivity)

/- Large square divisors form a small exceptional set. -/

def squares (K n : ℕ) := (Ico K n).biUnion fun i => mults n ((i + 1) ^ 2)

lemma regular_of_mem {K : ℕ} (hy : y ∈ Icc 1 n) (hs : y ∉ squares K n) : Regular K y := by
  obtain ⟨a, b, he, hsf⟩ := Nat.sq_mul_squarefree y
  refine ⟨a, b, he, hsf, ?_⟩
  by_contra! hb
  have hd : b ^ 2 ∣ y := ⟨a, he.symm⟩
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
    ((Nat.le_of_dvd (mem_Icc.mp hy).1 hd).trans (mem_Icc.mp hy).2)
  apply hs
  refine mem_biUnion.mpr ⟨b - 1, mem_Ico.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  exact mem_filter.mpr ⟨hy, hd⟩

lemma square_bound {K : ℕ} (hk : 2 ≤ K) (hn : K ≤ n) : K * (squares K n).card ≤ n := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hs : ((squares K n).card : ℝ) ≤ n / (K : ℝ) := by
    let g (i : ℕ) : ℝ := -(n : ℝ) / i
    calc
      _ ≤ ↑(∑ i ∈ Ico K n, (mults n ((i + 1) ^ 2)).card) := by
        exact_mod_cast (card_biUnion_le (s := Ico K n) (t := fun i => mults n ((i + 1) ^ 2)))
      _ ≤ ∑ i ∈ Ico K n, (g (i + 1) - g i) := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro i hi
        have hp : 0 < i := by have := (mem_Ico.mp hi).1; omega
        rw [card_mults, w]
        refine Nat.cast_div_le.trans ?_
        unfold g
        push_cast
        field_simp
        nlinarith
      _ = g n - g K := sum_Ico_sub g hn
      _ ≤ _ := by
        unfold g
        rw [neg_div, neg_div]
        linarith [show (0 : ℝ) ≤ n / (n : ℝ) by positivity]
  rw [le_div_iff₀ hk', mul_comm] at hs
  exact_mod_cast hs

lemma small_mean (K : ℕ) (hk : 2 ≤ K) :
    ∃ (m : ℕ) (f : ℕ → ℝ), (∀ y, 0 ≤ f y) ∧
      (∀ n y, y ≤ n → n ≤ K * y → m < y → Regular K y →
        1 ≤ (2 : ℝ) ^ (cuts n m y).card * f y) ∧
      ∀ᶠ n : ℕ in atTop, (K : ℝ) * (2 ^ K * ∑ y ∈ Icc 1 n, f y) ≤ n := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp : (0 : ℝ) < K * 2 ^ K := by positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hp) decay_mem.2
  obtain ⟨m, f, c, hf, hc, hpos, hcuts⟩ := iterate_blocks K hk j
  refine ⟨m, f, hpos, hcuts, ?_⟩
  filter_upwards [hf.limit.eventually (gt_mem_nhds (hc.trans_lt hj)),
    eventually_gt_atTop 0] with n hn hn'
  change (∑ y ∈ Icc 1 n, f y) / (n : ℝ) < 1 / (K * (2 : ℝ) ^ K) at hn
  rw [div_lt_div_iff₀ (by positivity) hp, one_mul, mul_comm, mul_assoc] at hn
  exact hn.le

theorem exceptional_bound (K : ℕ) (hk : 2 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, K * ((Icc 1 n).filter (fun y => h n y < K)).card ≤ 4 * n := by
  classical
  obtain ⟨m, f, hpos, hcuts, hlim⟩ := small_mean K hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlim
  refine ⟨N + K * (m + 1), ?_⟩
  intro n hn
  have hkn : K ≤ n := by rw [mul_add, mul_one] at hn; omega
  have hm : m ≤ n / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; rw [mul_add, mul_one] at hn; omega)
  let E := (Icc 1 n).filter fun y => h n y < K
  let G := E \ (Icc 1 (n / K) ∪ squares K n)
  have hs : G ⊆ Icc 1 n := fun _ hy => (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hG : K * G.card ≤ n := by
    have hcount : (G.card : ℝ) ≤ (2 : ℝ) ^ K * ∑ y ∈ Icc 1 n, f y := by
      calc
        _ = ∑ _y ∈ G, (1 : ℝ) := by simp
        _ ≤ ∑ y ∈ G, (2 : ℝ) ^ K * f y := by
          apply sum_le_sum
          intro y hy
          obtain ⟨he, hbad⟩ := mem_sdiff.mp hy
          obtain ⟨hy', hlt⟩ := mem_filter.mp he
          have hy1 := (mem_Icc.mp hy').1
          have hgt : n / K < y := by
            by_contra! h
            exact hbad (mem_union_left _ (mem_Icc.mpr ⟨hy1, h⟩))
          have hyn : n ≤ K * y := by
            rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm] at hgt
            exact hgt.le
          have hr := regular_of_mem (K := K) hy' (fun h => hbad (mem_union_right _ h))
          have hle : (cuts n m y).card ≤ h n y := by
            apply card_le_card
            intro d hd
            exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
          exact (hcuts n y (mem_Icc.mp hy').2 hyn (hm.trans_lt hgt) hr).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hle.trans hlt.le)) (hpos y))
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => hpos y)) (by positivity)
    exact_mod_cast (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg K)).trans (hN n (by omega))
  have hcard : E.card ≤ G.card + ((Icc 1 (n / K)).card + (squares K n).card) := by
    have sub : E ⊆ G ∪ (Icc 1 (n / K) ∪ squares K n) := by
      intro y hy
      by_cases h : y ∈ Icc 1 (n / K) ∪ squares K n
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have hh := Nat.mul_le_mul_left K hcard
  simp only [Nat.card_Icc, Nat.add_sub_cancel, mul_add] at hh
  have hdiv := Nat.mul_div_le n K
  have hsq := square_bound hk hkn
  change K * E.card ≤ _
  omega

end

end Erdos872Disproof

open Erdos872Disproof Filter

theorem OMA.disproof : ¬ (type_of% @Erdos872.erdos_872.parts.i) := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / ε)
  let K := k + 2
  have hK : 2 ≤ K := by omega
  have hlt : 8 < (K : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hk.trans_le (by exact_mod_cast (show k ≤ K by omega)))
  obtain ⟨N, hN⟩ := exceptional_bound K hK
  obtain ⟨n, hn, hn', hl⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and h)).exists
  have hg := game_length_bound n K hK
  have hb : K * Erdos872.L n ≤ 8 * n := by have := hN n hn; omega
  have hb' : (K : ℝ) * Erdos872.L n ≤ 8 * (n : ℝ) := by exact_mod_cast hb
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) K)
  rw [← mul_assoc] at hmul
  exact (mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < n)).not_ge (hmul.trans hb')
