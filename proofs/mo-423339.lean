import OMAStatements.S_mo_423339
import Mathlib.Tactic

open OMA.S_mo_423339

namespace HerbrandProof

variable {G Q : Type*} [Group G] [Group Q] (R : RamificationData G)

private lemma chainEq {a b c : QNN} (h : qEq a b) (k : qEq b c) : qEq a c := by
  unfold qEq at *
  apply Nat.eq_of_mul_eq_mul_right b.den_pos
  calc
    _ = a.num * b.den * c.den := by ring
    _ = b.num * c.den * a.den := by rw [h]; ring
    _ = _ := by rw [k]; ring

private lemma sizePos (n : ℕ) : 0 < lowerSize R n :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨R.complete 1, R.inLower_one n⟩)

private lemma sumStrict : StrictMono (lowerSum R) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [lowerSum]
  exact Nat.lt_add_of_pos_right (sizePos R _)

private lemma gap {p q d e x y z : ℕ} (h : p + z ≤ q) (hx : x < z * d) (he : 0 < e) :
    (p * d + x) * e < (q * e + y) * d := by
  calc
    _ < (p * d + z * d) * e := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hx _) he
    _ = (p + z) * d * e := by ring
    _ ≤ q * d * e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ ≤ (q * e + y) * d := by rw [mul_right_comm q d e]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private lemma apart (a b : QNN) (h : a.num / a.den < b.num / b.den) :
    qLt a b ∧ qLt (herbrandPhi R a) (herbrandPhi R b) := by
  have ha := Nat.mod_lt a.num a.den_pos
  constructor
  · have h' := gap (d := a.den) (y := b.num % b.den) (z := 1) h
      (by simpa using ha : a.num % a.den < 1 * a.den) b.den_pos
    simpa only [qLt, Nat.div_add_mod'] using h'
  · unfold qLt herbrandPhi
    dsimp only
    rw [← mul_assoc, ← mul_assoc, mul_right_comm _ (lowerSize R 0),
      mul_right_comm _ (lowerSize R 0), Nat.mul_lt_mul_right (sizePos R 0)]
    apply gap (z := lowerSize R (a.num / a.den + 1)) _ _ b.den_pos
    · rw [← lowerSum]
      exact (sumStrict R).monotone h
    · rw [mul_comm (lowerSize R _) a.den]
      exact Nat.mul_lt_mul_of_pos_right ha (sizePos R _)

private lemma orderPhi (a b : QNN) :
    qLt (herbrandPhi R a) (herbrandPhi R b) ↔ qLt a b := by
  rcases lt_trichotomy (a.num / a.den) (b.num / b.den) with h | h | h
  · exact iff_of_true (apart R a b h).2 (apart R a b h).1
  · have ha := Nat.div_add_mod' a.num a.den
    rw [h] at ha
    have hb := Nat.div_add_mod' b.num b.den
    unfold qLt herbrandPhi
    dsimp only
    rw [h, ← mul_assoc, ← mul_assoc, mul_right_comm _ (lowerSize R 0),
      mul_right_comm _ (lowerSize R 0), Nat.mul_lt_mul_right (sizePos R 0)]
    rw [add_mul, add_mul, mul_right_comm (lowerSum R _) a.den, add_lt_add_iff_left,
      mul_right_comm (a.num % a.den), mul_right_comm (b.num % b.den),
      Nat.mul_lt_mul_right (sizePos R _)]
    have ea := congrArg (· * b.den) ha
    have eb := congrArg (· * a.den) hb
    constructor <;> intro t <;> linarith only [ea, eb, t]
  · obtain ⟨h₁, h₂⟩ := apart R b a h
    exact iff_of_false (not_lt_of_ge (le_of_lt h₂)) (not_lt_of_ge (le_of_lt h₁))

private lemma equalPhi (a b : QNN) :
    qEq (herbrandPhi R a) (herbrandPhi R b) ↔ qEq a b := by
  have h := orderPhi R a b
  have k := orderPhi R b a
  unfold qEq qLt at *
  omega

private lemma ontoPhi (v : QNN) : ∃ u, qEq (herbrandPhi R u) v := by
  let t := v.num * lowerSize R 0
  have ex : ∃ n, t < lowerSum R (n + 1) * v.den := by
    refine ⟨t, ?_⟩
    exact le_trans ((sumStrict R).id_le (t + 1)) (Nat.le_mul_of_pos_right _ v.den_pos)
  let n := Nat.find ex
  have hi : t < lowerSum R (n + 1) * v.den := Nat.find_spec ex
  have lo : lowerSum R n * v.den ≤ t := by
    cases hn : n with
    | zero => simp [lowerSum]
    | succ k =>
      exact le_of_not_gt (Nat.find_min ex (show k < n by omega))
  let r := t - lowerSum R n * v.den
  let d := lowerSize R (n + 1) * v.den
  have hd : 0 < d := Nat.mul_pos (sizePos R _) v.den_pos
  have hr : r < d := by
    rw [lowerSum, add_mul] at hi
    unfold r d
    omega
  refine ⟨⟨r + d * n, d, hd⟩, ?_⟩
  unfold qEq herbrandPhi
  dsimp only
  rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  calc
    _ = d * (lowerSum R n * v.den + r) := by unfold d; ring
    _ = d * t := by rw [Nat.add_sub_of_le lo]
    _ = _ := by unfold t; ring

private lemma down {i j : ℕ} {s : G} (h : i ≤ j) (hs : R.inLower j s = true) :
    R.inLower i s = true := by
  induction h with
  | refl => exact hs
  | step _ ih => exact ih (R.inLower_anti _ _ hs)

private lemma translate {m : ℕ} {s : G} (hs : R.inLower m s = true) (g : G) :
    R.inLower m (s * g) = R.inLower m g := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simpa using R.inLower_mul m _ _ (R.inLower_inv m s hs) h
  · exact R.inLower_mul m s g hs

variable (π : QuotientMap G Q)

private lemma mapOne : π.toFun 1 = 1 := by
  apply mul_left_cancel (a := π.toFun 1)
  rw [← π.map_mul, one_mul, mul_one]

variable [DecidableEq Q]

private lemma kerPos (n : ℕ) : 0 < kerSize R π n := by
  apply List.length_pos_of_mem (a := (1 : G))
  exact List.mem_filter.mpr ⟨R.complete _, by simp [R.inLower_one, mapOne π]⟩

private lemma indicatorSum {α : Type*} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih, add_comm]

private lemma depthSum (m : ℕ) (s : G) (hs : R.inLower m s = true) :
    cosetDepthSum R π m s = kerSize R π 0 + kerSum R π m := by
  let l := R.elems.filter (fun h => decide (π.toFun h = 1))
  have level (j : ℕ) (hj : R.inLower j s = true) :
      (l.map (fun h => if R.inLower j (s * h) then 1 else 0)).sum = kerSize R π j := by
    simp_rw [translate R hj]
    rw [indicatorSum]
    unfold l kerSize
    rw [List.filter_filter]
  change (l.map (fun h => depthUpTo R m (s * h))).sum = _
  induction m with
  | zero =>
    simpa [depthUpTo, List.range_succ, List.countP_cons, kerSum] using level 0 hs
  | succ m ih =>
    have step (x : G) : depthUpTo R (m + 1) x =
        depthUpTo R m x + if R.inLower (m + 1) x then 1 else 0 := by
      unfold depthUpTo
      rw [List.range_succ, List.countP_append]
      simp [List.countP_cons]
    simp_rw [step]
    rw [List.sum_map_add, ih (R.inLower_anti _ _ hs), level _ hs, kerSum, add_assoc]

private lemma countImage (qs : List Q) (nd : qs.Nodup) (all : ∀ q, q ∈ qs) (n : ℕ) :
    quotImageSize R π qs n * kerSize R π n = lowerSize R n := by
  classical
  let A := (R.elems.filter (R.inLower n)).toFinset
  let B := (R.elems.filter (fun g => R.inLower n g && decide (π.toFun g = 1))).toFinset
  have memA (g : G) : g ∈ A ↔ R.inLower n g = true := by simp [A, R.complete]
  have memB (g : G) : g ∈ B ↔ R.inLower n g = true ∧ π.toFun g = 1 := by
    simp [B, R.complete]
  have im : quotImageSize R π qs n = (A.image π.toFun).card := by
    unfold quotImageSize
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    congr 1
    ext q
    simp [List.any_eq_true, all, R.complete, memA]
  have fiber (q : Q) (hq : q ∈ A.image π.toFun) :
      B.card = (A.filter fun g => π.toFun g = q).card := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    have hs' := (memA s).mp hs
    apply Finset.card_bijective (fun g => s * g) (Group.mulLeft_bijective s)
    intro g
    simp [memA, memB, translate R hs', π.map_mul]
  rw [im, show kerSize R π n = B.card from (List.toFinset_card_of_nodup (R.nodup.filter _)).symm,
    show lowerSize R n = A.card from (List.toFinset_card_of_nodup (R.nodup.filter _)).symm,
    Finset.card_eq_sum_card_image π.toFun A]
  simpa using Finset.sum_congr (s₁ := A.image π.toFun) rfl fiber

private lemma locate (f : ℕ → QNN) (w : QNN) (m b : ℕ)
    (hm : qLeBool (f m) w = true)
    (later : ∀ i, m < i → qLeBool (f i) w ≠ true) (hb : m ≤ b) :
    findIntervalAux f w b = m := by
  induction b with
  | zero =>
    have : m = 0 := by omega
    rw [this, findIntervalAux]
  | succ b ih =>
    rw [findIntervalAux]
    rcases hb.eq_or_lt with h | h
    · rw [← h, if_pos hm]
    · rw [if_neg (later _ h), ih (by omega)]

private lemma interval {s k d r t e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hk : 0 < k) (hr : r < d) (h : (s * d + r * k) * e = t * d) :
    s * e ≤ t ∧ t < (s + k) * e ∧ (t - s * e) * d = r * k * e := by
  have eq : t * d = s * e * d + r * k * e := by rw [← h]; ring
  refine ⟨Nat.le_of_mul_le_mul_right (by rw [eq]; exact Nat.le_add_right _ _) hd, ?_, ?_⟩
  · apply (Nat.mul_lt_mul_right hd).mp
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hr hk) he
    linarith only [eq, hlt]
  · rw [Nat.sub_mul, eq, Nat.add_sub_cancel_left]

private lemma shiftIndex (u w : QNN) (hw : qEq (kerPhi R π u) w) :
    let m := u.num / u.den
    let t := w.num * kerSize R π 0
    findIntervalAux (fun i => kerPhi R π (qNat i)) w (t / w.den + 1) = m ∧
    (t - kerSum R π m * w.den) * u.den =
      u.num % u.den * kerSize R π (m + 1) * w.den := by
  let m := u.num / u.den
  let t := w.num * kerSize R π 0
  have eq : (kerSum R π m * u.den + u.num % u.den * kerSize R π (m + 1)) * w.den =
      t * u.den := by
    unfold t
    rw [mul_assoc w.num]
    exact hw
  obtain ⟨lo, hi, diff⟩ := interval u.den_pos w.den_pos (kerPos R π (m + 1))
    (Nat.mod_lt _ u.den_pos) eq
  have mono : StrictMono (kerSum R π) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [kerSum]
    exact Nat.lt_add_of_pos_right (kerPos R π _)
  have test (i : ℕ) : qLeBool (kerPhi R π (qNat i)) w = true ↔ kerSum R π i * w.den ≤ t := by
    simp [qLeBool, kerPhi, qNat, Nat.mod_one, t]
  refine ⟨locate _ _ _ _ ((test m).mpr lo) ?_ ?_, diff⟩
  · intro i h
    rw [ne_eq, test]
    apply not_le.mpr
    rw [← kerSum] at hi
    exact hi.trans_le (Nat.mul_le_mul_right _ (mono.monotone h))
  · apply Nat.le_succ_of_le
    exact (Nat.le_div_iff_mul_le w.den_pos).mpr
      ((Nat.mul_le_mul_right w.den (mono.id_le m)).trans lo)

private lemma compose (qs : List Q) (nd : qs.Nodup) (all : ∀ q, q ∈ qs)
    (u w : QNN) (hw : qEq (kerPhi R π u) w) :
    qEq (quotPhi R π qs all w) (herbrandPhi R u) := by
  have count := countImage R π qs nd all
  have nodes (i : ℕ) : quotPhiNodeNum R π qs i = lowerSum R i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [quotPhiNodeNum, ih, count, lowerSum]
  obtain ⟨idx, diff⟩ := shiftIndex R π u w hw
  unfold qEq quotPhi herbrandPhi
  dsimp only
  rw [idx, nodes, count 0, ← count (u.num / u.den + 1)]
  have he := congrArg (fun x => x * quotImageSize R π qs (u.num / u.den + 1) * lowerSize R 0) diff
  linarith only [he]

private lemma upper (qs : List Q) (nd : qs.Nodup) (all : ∀ q, q ∈ qs) (v : QNN) (q : Q) :
    inQuotUpper R π qs all v q ↔ ∃ g, π.toFun g = q ∧ inUpper R v g := by
  constructor
  · rintro ⟨w, hw, u, hu, g, hg, h⟩
    have e := compose R π qs nd all u w hu
    exact ⟨g, hg, u, chainEq (a := herbrandPhi R u) (Eq.symm e) hw, h⟩
  · rintro ⟨g, hg, u, hu, h⟩
    exact ⟨kerPhi R π u, chainEq (compose R π qs nd all u _ rfl) hu, u, rfl, g, hg, h⟩

private lemma concrete (g : C4) (h : inUpper c4Ram ⟨3, 2, by decide⟩ g) :
    c4Ram.inLower 2 g = true := by
  obtain ⟨u, hu, hg⟩ := h
  have two : qEq (herbrandPhi c4Ram (qNat 2)) ⟨3, 2, by decide⟩ := by rfl
  have eq := (equalPhi c4Ram u (qNat 2)).mp (chainEq hu (Eq.symm two))
  have num : u.num = 2 * u.den := by simpa [qEq, qNat] using eq
  have ceil : qCeil u = 2 := by
    have hd := u.den_pos
    unfold qCeil
    rw [num, show 2 * u.den + u.den - 1 = u.den - 1 + u.den * 2 by omega,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega : u.den - 1 < u.den)]
  rwa [ceil] at hg

end HerbrandProof

open HerbrandProof

theorem OMA.solution : type_of% @OMA.S_mo_423339.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ R
    refine ⟨?_, fun a b => (equalPhi R a b).mpr, fun a b => (orderPhi R a b).mpr, ?_⟩
    · simp [qEq, herbrandPhi, qNat, lowerSum]
    · intro v
      obtain ⟨u, hu⟩ := ontoPhi R v
      refine ⟨u, hu, fun a ha => (equalPhi R a u).mp ?_⟩
      exact chainEq ha (Eq.symm hu)
  · intro G Q _ _ _ R π m s hs hmax
    refine ⟨fun h _ j hj => translate R (down R hj hs) h, ?_, ?_⟩
    · intro h hh j hj
      cases he : R.inLower j (s * h) with
      | false => rfl
      | true =>
        have bad := down R (show m + 1 ≤ j from hj) he
        rw [hmax h hh] at bad
        contradiction
    · simp [qEq, cosetDepthAvg, qAdd, qNat, kerPhi, Nat.mod_one, depthSum R π m s hs]
  · intro G Q _ _ _ R π qs nd all
    exact ⟨countImage R π qs nd all, fun u => compose R π qs nd all u _ rfl,
      upper R π qs nd all⟩
  · refine ⟨by rfl, by rfl, by rfl, by rfl, ⟨qNat 2, by rfl, by rfl⟩, ?_, ?_⟩
    · intro h
      exact (by decide : c4Ram.inLower 2 C4.e1 ≠ true) (concrete _ h)
    · intro h
      obtain ⟨g, hg, hu⟩ := (upper c4Ram c4ToC2 c2Elems (by decide)
        (fun q => by cases q <;> decide) _ _).mp h
      have hl := concrete g hu
      cases g <;> revert hg hl <;> decide
