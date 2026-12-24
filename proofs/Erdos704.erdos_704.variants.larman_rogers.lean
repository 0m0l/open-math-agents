import FormalConjectures.ErdosProblems.«704»
import Mathlib.Data.ZMod.Basic

namespace OMA.E704LR
open Finset Filter InnerProductSpace
open scoped Topology Classical

abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Lat (n : ℕ) := Fin n → ℤ
abbrev Gr (n m : ℕ) := Fin n → ZMod m

def emb (n : ℕ) : Lat n →+ Sp n where
  toFun p := WithLp.toLp 2 fun i => (p i : ℝ)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

def res {n : ℕ} (m : ℕ) : Lat n →+ Gr n m where
  toFun p i := (p i : ZMod m)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

def rep {n m : ℕ} (p : Gr n m) : Lat n := fun i => (p i).val
def lsq {n : ℕ} (p q : Lat n) : ℕ := ∑ i, (p i - q i).natAbs ^ 2
def ctr {n : ℕ} (a : ℕ) (p c : Lat n) : Lat n := a • p + (2 * a + 1) • c
def dig {n a : ℕ} (r : Fin n → Fin a) : Lat n := fun i => (r i).val
noncomputable def rnd {n : ℕ} (B : ℝ) (x : Sp n) : Lat n := fun i => ⌊B * x i⌋
def Sep {n m : ℕ} (C : Finset (Gr n (2 * m))) : Prop :=
  ∀ p q : Lat n, res (2 * m) p ∈ C → res (2 * m) q ∈ C → p ≠ q → (3 : ℝ) / 2 * m < dist (emb n p) (emb n q)
structure Near {n m : ℕ} (C : Finset (Gr n (2 * m))) (p c : Lat n) : Prop where
  mem : res (2 * m) c ∈ C
  close : dist (emb n p) (emb n c) ≤ (3 : ℝ) / 2 * m
  min : ∀ z : Lat n, res (2 * m) z ∈ C → dist (emb n p) (emb n c) ≤ dist (emb n p) (emb n z)

lemma emb_nsmul {n : ℕ} (a : ℕ) (p : Lat n) : emb n (a • p) = (a : ℝ) • emb n p := by ext i; simp [emb, nsmul_eq_mul]
lemma res_rep {n m : ℕ} [NeZero m] (p : Gr n m) : res m (rep p) = p := funext fun i => by simp [rep, res]
lemma res_per {n m : ℕ} (p z : Lat n) : res m (p + m • z) = res m p := funext fun i => by simp [res, nsmul_eq_mul]
lemma res_congr {n m : ℕ} {p q : Lat n} (h : res m p = res m q) : ∃ z : Lat n, q = p + m • z := by
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h i)
  exact ⟨z, funext fun i => by change q i = p i + (m : ℤ) * z i; linarith [hz i]⟩
lemma card_gr (n M : ℕ) [NeZero M] : Fintype.card (Gr n M) = M ^ n := by simp [Gr, Fintype.card_pi, ZMod.card]
lemma dist_tr {n : ℕ} (p q z : Lat n) : dist (emb n (p + z)) (emb n (q + z)) = dist (emb n p) (emb n q) := by rw [map_add, map_add, dist_add_right]

lemma norm_coord {n : ℕ} (x : Sp n) (B : ℝ) (hB : ∀ i, |x i| ≤ B) : ‖x‖ ≤ n * B := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hx : (∑ i, x i • b i) = x := by simpa [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc ‖x‖ = ‖∑ i, x i • b i‖ := congrArg norm hx.symm
    _ ≤ ∑ i, ‖x i • b i‖ := norm_sum_le ..
    _ = ∑ i, |x i| := by simp [norm_smul, b.norm_eq_one, Real.norm_eq_abs]
    _ ≤ n * B := (sum_le_sum fun i _ => hB i).trans_eq (by simp [nsmul_eq_mul])

lemma Near.per {n m : ℕ} {C : Finset (Gr n (2 * m))} {p c : Lat n} (h : Near C p c) (z : Lat n) :
    Near C (p + (2 * m) • z) (c + (2 * m) • z) :=
  ⟨by rw [res_per]; exact h.mem, by rw [dist_tr]; exact h.close, fun y hy => by
    let y' := y - (2 * m) • z; have he : y' + (2 * m) • z = y := sub_add_cancel ..
    have hu := res_per (m := 2 * m) y' z; rw [he] at hu
    have hd := dist_tr p y' ((2 * m) • z); rw [he] at hd; rw [dist_tr, hd]; exact h.min y' (hu ▸ hy)⟩

lemma ctr_per {n : ℕ} (a m : ℕ) (p c z r : Lat n) : ctr a (p + (2 * m) • z) (c + (2 * m) • z) + r = ctr a p c + r + (2 * m * (3 * a + 1)) • z := by
  funext i; change (a : ℤ) * (p i + (2 * m : ℕ) * z i) + (2 * a + 1 : ℕ) * (c i + (2 * m : ℕ) * z i) + r i =
    (a : ℤ) * p i + (2 * a + 1 : ℕ) * c i + r i + (2 * m * (3 * a + 1) : ℕ) * z i; push_cast; ring

lemma dig_near {n a : ℕ} (u : Lat n) (r : Fin n → Fin a) : dist (emb n (u + dig r)) (emb n u) ≤ (n : ℝ) * a := by
  rw [map_add, dist_eq_norm, add_sub_cancel_left]
  refine norm_coord _ _ fun i => ?_
  change |(((r i).val : ℤ) : ℝ)| ≤ a; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (r i).isLt.le

lemma scaled_gap {n m a : ℕ} {C : Finset (Gr n (2 * m))} (hL : 4 * (n : ℝ) * ((a : ℝ) + 1) < m) (hS : Sep C)
    {p q c d : Lat n} (hP : Near C p c) (hQ : Near C q d) {X Y : Sp n}
    (hX : dist X (emb n (ctr a p c)) ≤ n * ((a : ℝ) + 1)) (hY : dist Y (emb n (ctr a q d)) ≤ n * ((a : ℝ) + 1)) :
    (c = d → dist X Y < (m : ℝ) * (3 * a + 1)) ∧ (c ≠ d → (m : ℝ) * (3 * a + 1) < dist X Y) := by
  let U := emb n (ctr a p c); let V := emb n (ctr a q d)
  have hUp := dist_triangle4_right X Y U V; have hDn := dist_triangle4_right U V X Y; rw [dist_comm U X, dist_comm V Y] at hDn
  have hec (u v : Lat n) : emb n (ctr a u v) = (a : ℝ) • emb n u + (2 * (a : ℝ) + 1) • emb n v := by rw [ctr, map_add, emb_nsmul, emb_nsmul]; push_cast; rfl
  constructor
  · rintro rfl
    have hxy : dist (emb n p) (emb n q) ≤ 2 * (3 / 2 * (m : ℝ)) := by linarith [dist_triangle (emb n p) (emb n c) (emb n q), dist_comm (emb n c) (emb n q), hP.close, hQ.close]
    have hup : dist U V ≤ 2 * (a : ℝ) * (3 / 2 * m) := by
      dsimp [U, V]; rw [hec, hec, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg a), ← dist_eq_norm]
      nlinarith [mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α := ℝ) a)]
    nlinarith
  · intro hne
    have hsep : (2 * (a : ℝ) + 1) * dist (emb n c) (emb n d) ≤ dist U V := by
      dsimp [U, V]; rw [hec, hec]
      by_cases hcd : emb n c = emb n d
      · rw [hcd, dist_self, mul_zero]; exact dist_nonneg
      · have hx' := pow_le_pow_left₀ dist_nonneg (hP.min d hQ.mem) 2; have hy' := pow_le_pow_left₀ dist_nonneg (hQ.min c hP.mem) 2
        simp only [dist_eq_norm, norm_sub_sq_real] at hx' hy'
        have hin : 0 ≤ inner ℝ (emb n p - emb n q) (emb n c - emb n d) := by simp only [inner_sub_left, inner_sub_right]; linarith
        let w := emb n c - emb n d; have hw : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hcd)
        rw [dist_eq_norm, dist_eq_norm, show ((a : ℝ) • emb n p + (2 * (a : ℝ) + 1) • emb n c) - ((a : ℝ) • emb n q + (2 * (a : ℝ) + 1) • emb n d) = (a : ℝ) • (emb n p - emb n q) + (2 * (a : ℝ) + 1) • w by dsimp [w]; module]
        have hi := real_inner_le_norm ((a : ℝ) • (emb n p - emb n q) + (2 * (a : ℝ) + 1) • w) w
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
        exact (mul_le_mul_iff_left₀ hw).1 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hin])
    have hlow : (2 * (a : ℝ) + 1) * (3 / 2 * m) < dist U V := (mul_lt_mul_of_pos_left (hS c d hP.mem hQ.mem hne) (by positivity)).trans_le hsep
    nlinarith

lemma grid_const (D : ℝ) (hD : 3 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (proj : Sp n → A) (S : Finset A),
      S.Nonempty ∧ Real.log (Fintype.card A : ℝ) ≤ (n : ℝ) ^ 3 ∧ (Fintype.card A : ℝ) / S.card ≤ D ^ n ∧
      ∀ (t : A) (x y : Sp n), proj x - t ∈ S → proj y - t ∈ S → dist x y ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_nat_gt (max 1 (D - 3)⁻¹)
  have haR : 0 < (a : ℝ) := (zero_lt_one.trans_le (le_max_left (1 : ℝ) _)).trans ha
  have haN : 0 < a := by exact_mod_cast haR
  have hD' : 0 < D - 3 := sub_pos.2 hD
  have hProd : 1 < (D - 3) * (a : ℝ) := (mul_inv_cancel₀ hD'.ne').symm.trans_lt (mul_lt_mul_of_pos_left ((le_max_right ..).trans_lt ha) hD')
  have hRat : ((3 * a + 1 : ℕ) : ℝ) / a ≤ D := (div_le_iff₀ haR).2 (by push_cast; nlinarith)
  let K : ℕ := 16 * (a + 1) * (3 * a + 1); have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (2 * K)] with n hn
  let m := 8 * (a + 1) * (n + 1); let M := 2 * m * (3 * a + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let : NeZero (2 * m) := ⟨by omega⟩; let : NeZero M := ⟨hM.ne'⟩
  have hL : 4 * (n : ℝ) * ((a : ℝ) + 1) < m := by dsimp [m]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) a)]
  have hpack : ∃ C : Finset (Gr n (2 * m)), Sep C ∧ ∀ p : Lat n, ∃ c : Lat n, res (2 * m) c ∈ C ∧ dist (emb n p) (emb n c) ≤ (3 : ℝ) / 2 * m := by
    let A := (univ : Finset (Gr n (2 * m))).powerset.filter Sep
    obtain ⟨C, hCA, hmax⟩ := A.exists_max_image card ⟨∅, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), by simp [Sep]⟩⟩
    have hs : Sep C := (mem_filter.1 hCA).2; refine ⟨C, hs, fun p => ?_⟩
    by_contra! hFar
    have hp : res (2 * m) p ∉ C := fun hp => (by positivity : (0 : ℝ) ≤ 3 / 2 * m).not_gt (by simpa using hFar p hp)
    have hNew {x y : Lat n} (hx : res (2 * m) x = res (2 * m) p) (hy : res (2 * m) y ∈ C) : (3 : ℝ) / 2 * m < dist (emb n x) (emb n y) := by
      obtain ⟨z, hxz⟩ := res_congr hx.symm; let y' := y - (2 * m) • z; have hyy : y' + (2 * m) • z = y := sub_add_cancel ..
      have hres := res_per (m := 2 * m) y' z; rw [hyy] at hres
      have hdy := dist_tr p y' ((2 * m) • z); rw [← hxz, hyy] at hdy; rw [hdy]; exact hFar y' (hres ▸ hy)
    have hSame {x y : Lat n} (hr : res (2 * m) x = res (2 * m) y) (hne : x ≠ y) : (3 : ℝ) / 2 * m < dist (emb n x) (emb n y) := by
      obtain ⟨z, hz⟩ := res_congr hr; have hnz : z ≠ 0 := fun h => hne (by simpa [h] using hz.symm)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hnz; change z i ≠ 0 at hi
      have hZ : (1 : ℝ) ≤ |(z i : ℝ)| := by
        rcases (by omega : 1 ≤ z i ∨ z i ≤ -1) with h | h
        · exact (by exact_mod_cast h : (1 : ℝ) ≤ z i).trans (le_abs_self _)
        · have : (z i : ℝ) ≤ -1 := by exact_mod_cast h
          exact (by linarith : (1 : ℝ) ≤ -(z i : ℝ)).trans (neg_le_abs _)
      have hnorm : 1 ≤ ‖emb n z‖ := hZ.trans (by simpa [emb, Real.norm_eq_abs] using PiLp.norm_apply_le (emb n z) i)
      have hd : dist (emb n x) (emb n y) = (2 * (m : ℝ)) * ‖emb n z‖ := by
        rw [hz, map_add, emb_nsmul, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul]; simp only [Nat.cast_mul, Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m)]
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [hd]; nlinarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2 * (m : ℝ) by positivity)]
    have hSep : Sep (insert (res (2 * m) p) C) := fun x y hx hy hne => by
      rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
      · exact hSame (hx.trans hy.symm) hne
      · exact hNew hx hy
      · rw [dist_comm]; exact hNew hy hx
      · exact hs x y hx hy hne
    have hCard := hmax (insert (res (2 * m) p) C) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hSep⟩)
    rw [card_insert_of_notMem hp] at hCard; omega
  obtain ⟨C, hSep, hCov⟩ := hpack
  have hEx (p : Gr n (2 * m)) : ∃ c, Near C (rep p) c := by
    obtain ⟨c0, hc0, hd0⟩ := hCov (rep p)
    let P (k : ℕ) := ∃ c : Lat n, res (2 * m) c ∈ C ∧ lsq (rep p) c = k
    have hP : ∃ k, P k := ⟨lsq (rep p) c0, c0, hc0, rfl⟩
    obtain ⟨c, hc, he⟩ := Nat.find_spec hP
    have hdsq (u v : Lat n) : dist (emb n u) (emb n v) ^ 2 = (lsq u v : ℝ) := by
      rw [dist_eq_norm, ← map_sub, PiLp.norm_sq_eq_of_L2]; simp [lsq, emb, Real.norm_eq_abs, sq_abs, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
    have hMin (z : Lat n) (hz : res (2 * m) z ∈ C) : dist (emb n (rep p)) (emb n c) ≤ dist (emb n (rep p)) (emb n z) :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [hdsq, hdsq, he]; exact_mod_cast Nat.find_min' hP ⟨z, hz, rfl⟩)
    exact ⟨c, hc, (hMin c0 hc0).trans hd0, hMin⟩
  choose c hc using hEx
  let B := (m : ℝ) * (3 * a + 1); have hB : 0 ≤ B := by dsimp [B]; positivity
  let col (u : Gr n (2 * m) × (Fin n → Fin a)) : Gr n M := res M (ctr a (rep u.1) (c u.1) + dig u.2)
  let S := (univ : Finset (Gr n (2 * m) × (Fin n → Fin a))).image col
  let proj (x : Sp n) : Gr n M := res M (rnd B x)
  have hcol_inj : Function.Injective col := by
    rintro ⟨p, r⟩ ⟨q, s⟩ he
    let P := ctr a (rep p) (c p) + dig r; let Q := ctr a (rep q) (c q) + dig s
    obtain ⟨z, hz⟩ := res_congr (show res M P = res M Q from he).symm
    let q' := rep q + (2 * m) • z; let d := c q + (2 * m) • z
    have hEq : P = ctr a q' d + dig s := hz.trans (ctr_per a m (rep q) (c q) z (dig s)).symm
    have hN : (n : ℝ) * a ≤ n * ((a : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hec : c p = d := by_contra fun hne => by
      have h := (scaled_gap hL hSep (hc p) ((hc q).per z) ((dig_near _ r).trans hN) ((dig_near _ s).trans hN)).2 hne
      change (m : ℝ) * (3 * a + 1) < dist (emb n P) (emb n (ctr a q' d + dig s)) at h; rw [← hEq, dist_self] at h
      have : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hL; exact (by positivity : (0 : ℝ) ≤ (m : ℝ) * (3 * a + 1)).not_gt h
    have hDig : a • rep p + dig r = a • q' + dig s := add_right_cancel (b := (2 * a + 1) • d) <| by
      change ctr a (rep p) (c p) + dig r = ctr a q' d + dig s at hEq; rw [hec] at hEq; simp only [ctr] at hEq
      simpa only [add_assoc, add_comm, add_left_comm] using hEq
    have hP (i : Fin n) : rep p i = q' i := by
      have h := congrFun hDig i; change (a : ℤ) * rep p i + (r i).val = (a : ℤ) * q' i + (s i).val at h
      have hr : ((r i).val : ℤ) < a := by exact_mod_cast (r i).isLt
      have hs : ((s i).val : ℤ) < a := by exact_mod_cast (s i).isLt
      rcases lt_trichotomy (rep p i) (q' i) with hlt | h' | hgt
      · linarith [mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ q' i - rep p i) (Nat.cast_nonneg (α := ℤ) a)]
      · exact h'
      · linarith [mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ rep p i - q' i) (Nat.cast_nonneg (α := ℤ) a)]
    have hpq : p = q := by simpa only [q', res_per, res_rep] using congrArg (res (2 * m)) (funext hP)
    refine Prod.ext hpq (funext fun i => Fin.ext ?_)
    have h := congrFun hDig i; change (a : ℤ) * rep p i + (r i).val = (a : ℤ) * q' i + (s i).val at h
    rw [hP i, add_left_cancel_iff] at h; exact_mod_cast h
  have hSize : S.card = (2 * m) ^ n * a ^ n := by rw [card_image_of_injective _ hcol_inj, card_univ, Fintype.card_prod, card_gr]; simp [Fintype.card_pi]
  refine ⟨Gr n M, inferInstance, inferInstance, proj, S, ⟨col (0, fun _ => ⟨0, haN⟩), mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_, ?_⟩
  · rw [card_gr, Nat.cast_pow, Real.log_pow]
    have hnR : (2 : ℝ) * K ≤ n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
    have hb : (M : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [show (M : ℝ) = (K : ℝ) * ((n : ℝ) + 1) by dsimp [M, m, K]; push_cast; ring]
      nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * n by linarith) (Nat.cast_nonneg (α := ℝ) K),
        mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg (α := ℝ) n)]
    calc (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hMp).trans (by linarith)) (Nat.cast_nonneg _)
      _ ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 3 := by ring
  · rw [card_gr, hSize]; push_cast; rw [show (M : ℝ) = (2 * (m : ℝ)) * ((3 * a + 1 : ℕ) : ℝ) by dsimp [M]; push_cast; ring, ← mul_pow, ← div_pow, mul_div_mul_left _ _ (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hRat n
  · intro t x y hx hy hDist
    obtain ⟨⟨p, r⟩, _, hp⟩ := mem_image.1 hx; obtain ⟨⟨q, s⟩, _, hq⟩ := mem_image.1 hy
    have htr {X : Sp n} {u v : Lat n} (d : Fin n → Fin a) (h : res M (rnd B X) - t = res M (ctr a u v + dig d)) :
        ∃ z : Lat n, dist (B • X - emb n (rep t)) (emb n (ctr a (u + (2 * m) • z) (v + (2 * m) • z))) ≤ n * ((a : ℝ) + 1) := by
      obtain ⟨z, hz⟩ := res_congr (show res M (ctr a u v + dig d + rep t) = res M (rnd B X) by rw [map_add, res_rep, ← h, sub_add_cancel])
      refine ⟨z, ?_⟩
      let w := ctr a (u + (2 * m) • z) (v + (2 * m) • z)
      have hNear : dist (B • X) (emb n (rnd B X)) ≤ n := by
        rw [dist_eq_norm, ← mul_one (n : ℝ)]; refine norm_coord _ _ fun i => ?_
        change |B * X i - (⌊B * X i⌋ : ℤ)| ≤ (1 : ℝ); rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]; linarith [Int.lt_floor_add_one (B * X i)]
      rw [show rnd B X = w + dig d + rep t by rw [ctr_per]; exact hz.trans (add_right_comm ..), map_add] at hNear
      have ht : dist (B • X - emb n (rep t)) (emb n (w + dig d)) = dist (B • X) (emb n (w + dig d) + emb n (rep t)) := by
        rw [← dist_add_right _ _ (emb n (rep t)), sub_add_cancel]
      linarith [dist_triangle (B • X - emb n (rep t)) (emb n (w + dig d)) (emb n w), dig_near w d]
    obtain ⟨z, hz⟩ := htr r hp.symm; obtain ⟨w, hw⟩ := htr s hq.symm
    have h := scaled_gap hL hSep ((hc p).per z) ((hc q).per w) hz hw
    have hXY : dist (B • x - emb n (rep t)) (B • y - emb n (rep t)) = B := by
      rw [dist_sub_right, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, ← dist_eq_norm, hDist, mul_one]
    by_cases he : c p + (2 * m) • z = c q + (2 * m) • w
    · have h1 := h.1 he; change dist _ _ < B at h1; rw [hXY] at h1; exact lt_irrefl B h1
    · have h2 := h.2 he; change B < dist _ _ at h2; rw [hXY] at h2; exact lt_irrefl B h2

end OMA.E704LR

open OMA.E704LR Finset Filter SimpleGraph
open scoped Topology Classical

theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.larman_rogers := fun C hC => by
  let D := (3 + C) / 2; have hD : 3 < D := by dsimp [D]; linarith
  have hDpos : 0 < D := by linarith
  have hb : 1 < C / D := (one_lt_div hDpos).2 (by dsimp [D]; linarith)
  have hpoly : ∀ᶠ n : ℕ in atTop, 2 + (n : ℝ) ^ 3 ≤ (C / D) ^ n := by
    have hlim : Tendsto (fun n : ℕ => (2 + (n : ℝ) ^ 3) / (C / D) ^ n) atTop (𝓝 0) := by
      simpa only [pow_zero, ← mul_div_assoc, mul_one, mul_zero, ← add_div, add_zero] using
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul (2 : ℝ)).add (tendsto_pow_const_div_const_pow_of_one_lt 3 hb)
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    simpa only [one_mul] using ((div_lt_iff₀ (pow_pos (by linarith : 0 < C / D) n)).1 hn).le
  filter_upwards [grid_const D hD, hpoly] with n ⟨A, grp, fin, proj, S, hS, hlog, hrat, hsafe⟩ hn
  letI := grp; letI := fin
  have hcov : ∃ T : Finset A, (T.card : ℝ) ≤ 1 + (1 + Real.log (Fintype.card A : ℝ)) * ((Fintype.card A : ℝ) / S.card) ∧ ∀ x : A, ∃ t ∈ T, x - t ∈ S := by
    have hs : 0 < S.card := card_pos.2 hS; have hsN : S.card ≤ Fintype.card A := card_le_univ S
    let N : ℝ := Fintype.card A; let s : ℝ := S.card
    have hs_pos : 0 < s := by dsimp [s]; exact_mod_cast hs
    have hs_le : s ≤ N := by dsimp [s, N]; exact_mod_cast hsN
    have hN_pos : 0 < N := hs_pos.trans_le hs_le
    have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ Fintype.card A by omega)
    let bd := (1 + Real.log N) * (N / s); let k := ⌈bd⌉₊
    have hbd : 0 ≤ bd := mul_nonneg (by linarith [Real.log_nonneg hN1]) (div_nonneg hN_pos.le hs_pos.le)
    have hexp : 1 + Real.log N ≤ (k : ℝ) * (s / N) := (by dsimp [bd]; field_simp : 1 + Real.log N = bd * (s / N)).trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil bd) (by positivity))
    have hprob : N * (1 - s / N) ^ k < 1 := calc
      _ ≤ N * Real.exp (-(s / N)) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 ((div_le_iff₀ hN_pos).2 (by simpa using hs_le))) (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(s / N))) k) hN_pos.le
      _ = N * Real.exp (-(k * (s / N))) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ N * Real.exp (-(1 + Real.log N)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hexp)) hN_pos.le
      _ = Real.exp (-1) := by rw [neg_add, Real.exp_add, Real.exp_neg (Real.log N), Real.exp_log hN_pos]; field_simp
      _ < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hcnt : Fintype.card A * (Fintype.card A - S.card) ^ k < Fintype.card A ^ k := by
      rw [show 1 - s / N = (N - s) / N by field_simp, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hN_pos _), one_mul, ← Nat.cast_sub hsN] at hprob
      dsimp [N] at hprob; exact_mod_cast hprob
    let good (x : A) := S.image (x - ·)
    have hgood (x t : A) : t ∈ good x ↔ x - t ∈ S := ⟨fun ht => by obtain ⟨a, ha, rfl⟩ := mem_image.1 ht; simpa using ha, fun ht => mem_image.2 ⟨x - t, ht, sub_sub_cancel ..⟩⟩
    let bad (x : A) := Fintype.piFinset fun _ : Fin k => (good x)ᶜ
    have hbad (x : A) : (bad x).card = (Fintype.card A - S.card) ^ k := by
      simp only [bad, good, Fintype.card_piFinset_const, card_compl, card_image_of_injective _ (sub_right_injective : Function.Injective (x - ·))]
    have hAll : (univ.biUnion bad).card < (univ : Finset (Fin k → A)).card :=
      (card_biUnion_le_card_mul _ _ _ fun x _ => (hbad x).le).trans_lt (by simpa only [card_univ, Fintype.card_pi_const] using hcnt)
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hAll
    refine ⟨univ.image w, (Nat.cast_le.2 (by simpa only [card_univ, Fintype.card_fin] using card_image_le (s := univ) (f := w) : (univ.image w).card ≤ k)).trans
      (by simpa only [add_comm] using (Nat.ceil_lt_add_one hbd).le), fun x => ?_⟩
    have ⟨i, hi⟩ : ∃ i, w i ∈ good x := by
      by_contra! h; exact hw (mem_biUnion.2 ⟨x, mem_univ _, Fintype.mem_piFinset.2 fun i => mem_compl.2 (h i)⟩)
    exact ⟨w i, mem_image_of_mem w (mem_univ i), (hgood ..).1 hi⟩
  obtain ⟨T, hT, hcover⟩ := hcov
  let col (x : Sp n) : ↥T := ⟨(hcover (proj x)).choose, (hcover (proj x)).choose_spec.1⟩
  have hc : (Erdos704.unitDistanceGraph n).Coloring ↥T := Coloring.mk col fun {x y} hxy he =>
    hsafe (col x : A) x y (hcover (proj x)).choose_spec.2 (he ▸ (hcover (proj y)).choose_spec.2) hxy
  have hprod : (1 + Real.log (Fintype.card A : ℝ)) * ((Fintype.card A : ℝ) / S.card) ≤ (1 + (n : ℝ) ^ 3) * D ^ n :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (mul_le_mul_of_nonneg_left hrat (by positivity))
  refine ⟨T.card, by simpa only [Fintype.card_coe] using hc.colorable, calc
    (T.card : ℝ) ≤ 1 + (1 + (n : ℝ) ^ 3) * D ^ n := hT.trans (by linarith)
    _ ≤ (2 + (n : ℝ) ^ 3) * D ^ n := by nlinarith only [one_le_pow₀ (by linarith : 1 ≤ D) (n := n)]
    _ ≤ (C / D) ^ n * D ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = C ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hDpos.ne']⟩
