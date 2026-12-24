import OMAStatements.S_mo_350906
import Mathlib.Tactic

open OMA.S_mo_350906
namespace ShuffleProof

variable {α : Type}

lemma app (l r : List ℚ) : sumRat (l ++ r) = sumRat l + sumRat r := by
  induction l <;> simp_all [sumRat, add_assoc]

lemma sz (l : List α) (f : α → ℚ) (h : ∀ a ∈ l, f a = 0) :
    sumRat (l.map f) = 0 := by
  induction l <;> simp_all [sumRat]

lemma sa (l : List α) (f g : α → ℚ) :
    sumRat (l.map fun a => f a + g a) = sumRat (l.map f) + sumRat (l.map g) := by
  induction l <;> simp_all [sumRat]; ring

lemma sm (l : List α) (c : ℚ) (f : α → ℚ) :
    sumRat (l.map fun a => c * f a) = c * sumRat (l.map f) := by
  induction l <;> simp_all [sumRat, mul_add]

lemma mc (f g : Series α) (a : α) (u : List α) :
    mulSeries f g (a :: u) = f [] * g (a :: u) + mulSeries (fun w => f (a :: w)) g u := by
  simp [mulSeries, splits, sumRat, Function.comp_def]

lemma mz (f : Series α) : mulSeries zeroSeries f = zeroSeries := by
  funext w
  exact sz _ _ (by simp [zeroSeries])

lemma om (f : Series α) : mulSeries oneSeries f = f := by
  funext w
  cases w with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a u =>
    rw [mc]
    change 1 * f (a :: u) + mulSeries zeroSeries f u = _
    simp [mz, zeroSeries]

lemma mo (f : Series α) : mulSeries f oneSeries = f := by
  funext w
  induction w generalizing f with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a w ih => rw [mc, ih]; simp [oneSeries]

lemma tl (F G : Tensor α) (a : α) (u v : List α) :
    mulTensor F G (a :: u, v) =
      sumRat ((splits v).map fun q => F ([], q.1) * G (a :: u, q.2)) +
      mulTensor (fun p => F (a :: p.1, p.2)) G (u,v) := by
  simp [mulTensor, splits, sumRat, Function.comp_def]

lemma tr (F G : Tensor α) (u : List α) (b : α) (v : List α) :
    mulTensor F G (u, b :: v) =
      sumRat ((splits u).map fun p => F (p.1, []) * G (p.2, b :: v)) +
      mulTensor (fun p => F (p.1, b :: p.2)) G (u,v) := by
  simp only [mulTensor, splits, List.map_cons, sumRat, List.map_map, Function.comp_def, sa]

lemma ta (F H G : Tensor α) :
    mulTensor (addTensor F H) G = addTensor (mulTensor F G) (mulTensor H G) := by
  funext p
  simp only [mulTensor, addTensor, add_mul, sa]

lemma expand (F A B C G : Tensor α) (a b : α) (u v : List α)
    (ha : ∀ s, F (a :: s, []) = A (s, []))
    (hb : ∀ t, F ([], b :: t) = B ([], t))
    (hc : ∀ s t, F (a :: s, b :: t) = A (s, b :: t) + B (a :: s, t) + C (s,t)) :
    mulTensor F G (a :: u, b :: v) = F ([],[]) * G (a :: u,b :: v) +
      mulTensor A G (u,b :: v) + mulTensor B G (a :: u,v) + mulTensor C G (u,v) := by
  rw [tl, tr, tr A, tl B]
  simp only [splits, List.map_cons, sumRat, List.map_map, Function.comp_def, ha, hb, hc]
  have e : (fun p : List α × List α => A (p.1,b :: p.2) + B (a :: p.1,p.2) + C (p.1,p.2)) =
      addTensor (addTensor (fun p => A (p.1,b :: p.2)) (fun p => B (a :: p.1,p.2))) C := rfl
  rw [e, ta, ta]
  simp only [addTensor]
  ring

def D (op : List α → List α → List (List α)) (f : Series α) : Tensor α :=
  fun p => sumRat ((op p.1 p.2).map f)

def shift (a : α) (f : Series α) : Series α := fun w => f (a :: w)

lemma prodRule (op : List α → List α → List (List α))
    (M : α → α → Series α → Series α)
    (law : ∀ a b f g w, M a b (mulSeries f g) w =
      f [] * M a b g w + mulSeries (M a b f) g w)
    (left : ∀ f v, D op f ([], v) = f v)
    (right : ∀ f u, D op f (u, []) = f u)
    (step : ∀ f a b u v, D op f (a :: u,b :: v) =
      D op (shift a f) (u,b :: v) + D op (shift b f) (a :: u,v) + D op (M a b f) (u,v))
    (f g : Series α) : D op (mulSeries f g) = mulTensor (D op f) (D op g) := by
  have aux (L : Series α → Series α)
      (h : ∀ p q w, L (mulSeries p q) w = p [] * L q w + mulSeries (L p) q w)
      (p : Series α) (z : List α × List α) :
      D op (L (mulSeries p g)) z = p [] * D op (L g) z + D op (mulSeries (L p) g) z := by
    unfold D
    rw [show L (mulSeries p g) = fun w => p [] * L g w + mulSeries (L p) g w from
      funext (h p g), sa, sm]
  funext ⟨u,v⟩
  induction u generalizing v f with
  | nil => simp [mulTensor, splits, sumRat, left, mulSeries]
  | cons a u ih =>
    induction v generalizing f with
    | nil => simp [mulTensor, splits, sumRat, right, mulSeries]
    | cons b v j =>
      rw [expand _ (D op (shift a f)) (D op (shift b f)) (D op (M a b f)) _ a b u v
        (by simp [right, shift]) (by simp [left, shift]) (step f a b)]
      rw [step, aux (shift a) (fun p q => mc p q a), aux (shift b) (fun p q => mc p q b),
        aux (M a b) (law a b), ih, j, ih, left, step g a b u v]
      ring

lemma zl (op : List α → List α → List (List α)) (p) : D op zeroSeries p = 0 :=
  sz _ _ (by simp [zeroSeries])

lemma shl (f : Series XY) (v) : D shuffle f ([], v) = f v := by
  simp [D, shuffle, sumRat]

lemma shr (f : Series XY) (u) : D shuffle f (u, []) = f u := by
  cases u <;> simp [D, shuffle, sumRat]

lemma stl (f : Series YIdx) (v) : D stuffle f ([], v) = f v := by
  simp [D, stuffle, sumRat]

lemma str (f : Series YIdx) (u) : D stuffle f (u, []) = f u := by
  cases u <;> simp [D, stuffle, sumRat]

lemma sh (f : Series XY) (a b u v) : D shuffle f (a :: u,b :: v) =
    D shuffle (shift a f) (u,b :: v) + D shuffle (shift b f) (a :: u,v) := by
  simp [D, shuffle, app, Function.comp_def]
  rfl

lemma st (f : Series YIdx) (a b u v) : D stuffle f (a :: u,b :: v) =
    D stuffle (shift a f) (u,b :: v) + D stuffle (shift b f) (a :: u,v) +
    D stuffle (shift (YIdx.add a b) f) (u,v) := by
  simp [D, stuffle, app, Function.comp_def, add_assoc]
  rfl

lemma shm (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) :=
  prodRule shuffle (fun _ _ _ => zeroSeries) (by simp [mz, zeroSeries])
    shl shr (by simp [sh, zl]) f g

lemma stm (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) :=
  prodRule stuffle (fun a b => shift (YIdx.add a b))
    (fun a b p q => mc p q (YIdx.add a b)) stl str st f g

lemma so (a : α) : shift a oneSeries = zeroSeries := rfl

lemma sho : D shuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u,v⟩
  cases u <;> cases v <;> simp [shl, shr, sh, so, zl, pureTensor, oneSeries]

lemma sto : D stuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u,v⟩
  cases u <;> cases v <;> simp [stl, str, st, so, zl, pureTensor, oneSeries]

lemma sg [DecidableEq α] (a c : α) :
    shift a (genSeries c) = if a = c then oneSeries else zeroSeries := by
  funext w
  cases w <;> by_cases h : a = c <;> simp [h, shift, genSeries, oneSeries, zeroSeries]

lemma shg (c : XY) : IsPrimShuffle (genSeries c) := by
  change D shuffle _ = _
  funext ⟨u,v⟩
  cases u <;> cases v <;>
    simp only [shl, shr, sh, sg, addTensor, pureTensor] <;>
    (try split_ifs) <;> simp [sho, zl, pureTensor, oneSeries, genSeries]

lemma pick (k i : Nat) (f : Nat → ℚ) :
    sumRat ((List.range k).map fun m => if i = m then f m else 0) =
      if i < k then f i else 0 := by
  induction k with
  | zero => simp [sumRat]
  | succ k ih =>
    rw [List.range_succ, List.map_append, app, ih]
    simp only [List.map_cons, List.map_nil, sumRat, add_zero]
    split_ifs <;> first | omega | simp_all

lemma stg (k : Nat) : deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  change D stuffle _ = _
  funext ⟨u,v⟩
  have zz (n : Nat) : sumRat (List.replicate n 0) = 0 := by
    induction n <;> simp_all [List.replicate_succ, sumRat]
  cases u with
  | nil => simp [stl, stuffleGenRHS, pureTensor, genSeries, oneSeries, zz]
  | cons a u =>
    cases v with
    | nil => simp [str, stuffleGenRHS, pureTensor, genSeries, oneSeries, zz]
    | cons b v =>
      have d (c : YIdx) (s t : WordY) :
          D stuffle (shift c (genSeries (yGen k))) (s,t) =
          if c = yGen k then oneSeries s * oneSeries t else 0 := by
        rw [sg]; split <;> simp [sto, zl, pureTensor]
      rw [st, d, d, d]
      obtain ⟨i⟩ := a
      obtain ⟨j⟩ := b
      cases u <;> cases v <;>
        simp [stuffleGenRHS, pureTensor, oneSeries, genSeries, zz, YIdx.add, yGen]
      have sw (m : Nat) : (if j = k - 1 - m then if i = m then (1 : ℚ) else 0 else 0) =
          if i = m then if j = k - 1 - m then 1 else 0 else 0 := by split_ifs <;> rfl
      simp only [sw, pick]
      split_ifs <;> first | rfl | omega

def decode : Nat → WordXY → WordY × Nat
  | i, [] => ([],i)
  | i, XY.x :: w => decode (i+1) w
  | i, XY.y :: w => (⟨i⟩ :: (decode 0 w).1, (decode 0 w).2)

lemma dx (n i : Nat) (w : WordXY) :
    decode i (List.replicate n XY.x ++ w) = decode (i+n) w := by
  induction n generalizing i <;> simp_all [List.replicate_succ, decode, Nat.add_right_comm]
  rfl

lemma ec (a : YIdx) (w : WordY) :
    encodeWord (a :: w) = List.replicate a.pred XY.x ++ XY.y :: encodeWord w := by
  simp [encodeWord, encodeGen]

lemma de (w : WordY) (k : Nat) :
    decode 0 (encodeWord w ++ List.replicate k XY.x) = (w,k) := by
  induction w with
  | nil => simpa [encodeWord, decode] using dx k 0 []
  | cons a w ih => rw [ec, List.append_assoc, dx]; simp [decode, ih]

lemma basis (w : WordY) (k : Nat) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
      if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  funext v
  have e : encodeWord v = encodeWord w ++ List.replicate k XY.x ↔ v = w ∧ k = 0 := by
    constructor
    · intro h
      have hv := de v 0
      simp only [List.replicate_zero, List.append_nil, h, de, Prod.mk.injEq] at hv
      exact ⟨hv.1.symm, hv.2⟩
    · rintro ⟨rfl,rfl⟩; simp
  unfold piYtilde
  simp only [e]
  by_cases hk : k = 0 <;> simp [hk, zeroSeries]

lemma co : corrTerm oneSeries = zeroSeries := by
  funext w
  unfold corrTerm
  cases w.length - 1 <;> simp [List.replicate_succ, oneSeries, zeroSeries]

lemma po : piYtilde oneSeries = oneSeries := by
  funext w
  cases w with
  | nil => rfl
  | cons a w => rw [piYtilde, ec]; cases a.pred <;> rfl

lemma pow1 (c : Series YIdx) : powDualSeries (zeroSeries,c) 1 = (zeroSeries,c) := by
  simp [powDualSeries, mulDualSeries, oneDualSeries, mz, mo]
  funext w
  simp [addSeries, zeroSeries]

lemma pow2 (c : Series YIdx) (n : Nat) :
    powDualSeries (zeroSeries,c) (n+2) = (zeroSeries,zeroSeries) := by
  have h : mulSeries c zeroSeries = zeroSeries := by
    funext w
    exact sz _ _ (by simp [zeroSeries])
  rw [powDualSeries, powDualSeries]
  simp only [mulDualSeries, mz, h, Prod.mk.injEq, true_and]
  funext w
  simp [addSeries, zeroSeries]

lemma gamma (f : Series XY) : gammaFactorDual (oneSeries,f) = (oneSeries,corrTerm f) := by
  unfold gammaFactorDual expDualSeries
  simp only [co]
  have z (n : Nat) : sumRat (List.replicate n 0) = 0 := by
    induction n <;> simp_all [List.replicate_succ, sumRat]
  apply Prod.ext <;> funext w <;> cases w with
  | nil => simp [List.range_succ_eq_map, powDualSeries, oneDualSeries, sumRat, factNat,
      zeroSeries, corrTerm, isY1PowerGe2]
  | cons a w =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, sumRat, pow1, pow2]
    simp [powDualSeries, oneDualSeries, factNat, zeroSeries, z]

lemma eds (f : Series XY) : edsMapDual (oneSeries,f) = (oneSeries,piY f) := by
  simp only [edsMapDual, gamma, po, mulDualSeries, om, mo, piY]

lemma comm (F G : Tensor α) : addTensor F G = addTensor G F := by
  funext p; exact add_comm _ _

lemma rep (f : Series XY) (n : Nat) :
    D shuffle f ([XY.y], List.replicate n XY.y) =
      ((n : ℚ) + 1) * f (List.replicate (n+1) XY.y) := by
  induction n generalizing f with
  | zero => simp [shr]
  | succ n ih =>
    rw [List.replicate_succ, sh, shl, ih]
    simp only [List.replicate_succ, shift, Nat.cast_succ]
    ring

lemma vanish (f : Series XY) (hf : IsPrimShuffle f) (n : Nat) (hn : 2 ≤ n) :
    piYtilde f (List.replicate n y1) = 0 := by
  have enc (m : Nat) : encodeWord (List.replicate m y1) = List.replicate m XY.y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, ec, ih]; rfl
  unfold piYtilde
  rw [enc]
  obtain _ | n := n
  · omega
  obtain _ | n := n
  · omega
  have h := rep f (n+1)
  change D shuffle f = _ at hf
  rw [hf] at h
  have e : oneSeries (List.replicate (n+1) XY.y) = 0 := rfl
  have p : ((↑(n+1 : Nat) : ℚ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp (show _ * _ = (0 : ℚ) from
    h.symm.trans (by simp [addTensor, pureTensor, e, show oneSeries [XY.y] = 0 from rfl]))).resolve_left p

lemma pair (g : Series YIdx) (hg : IsPrimStuffle g) :
    g [y1,y1] = -(1 / 2 : ℚ) * g [y2] := by
  have h := congrFun hg ([y1],[y1])
  simp [deltaStuffle, stuffle, sumRat, addTensor, pureTensor, oneSeries,
    show YIdx.add y1 y1 = y2 from rfl] at h
  linarith

lemma obstruction (f : Series XY) (hf : IsPrimShuffle f) (hne : f [XY.x,XY.y] ≠ 0) :
    ¬ IsPrimStuffle (piYtilde f) := by
  intro h
  have e : piYtilde f [y1,y1] = 0 := vanish f hf 2 le_rfl
  have r := pair _ h
  rw [e, show piYtilde f [y2] = f [XY.x,XY.y] from rfl] at r
  exact (mul_ne_zero (by norm_num : -(1 / 2 : ℚ) ≠ 0) hne) r.symm

lemma tensorProd (a b c d : Series α) :
    mulTensor (pureTensor a b) (pureTensor c d) = pureTensor (mulSeries a c) (mulSeries b d) := by
  have m (l : List (List α × List α)) (f : List α × List α → ℚ) (x : ℚ) :
      sumRat (l.map fun p => f p * x) = sumRat (l.map f) * x := by
    induction l <;> simp_all [sumRat, add_mul]
  funext p
  simp only [mulTensor, pureTensor, mulSeries, mul_mul_mul_comm (a _) (b _) (c _) (d _), sm, m]

lemma diff (f g : Series XY) (p) :
    deltaShuffle (subSeries f g) p = deltaShuffle f p - deltaShuffle g p := by
  unfold deltaShuffle subSeries
  induction shuffle p.1 p.2 <;> simp_all [sumRat]; ring

lemma sub {f g : Series XY} (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (subSeries f g) := by
  unfold IsPrimShuffle at *
  funext p
  rw [diff, hf, hg]
  simp only [addTensor, pureTensor, subSeries]
  ring

lemma bracket {f g : Series XY} (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (bracketSeries f g) := by
  have tb (F G H : Tensor XY) :
      mulTensor F (addTensor G H) = addTensor (mulTensor F G) (mulTensor F H) := by
    funext p; simp only [mulTensor, addTensor, mul_add, sa]
  unfold IsPrimShuffle at *
  funext p
  unfold bracketSeries
  rw [diff, shm, shm, hf, hg]
  simp only [ta, tb, tensorProd, om, mo, addTensor, pureTensor, subSeries]
  ring

def Homog (f : Series XY) (n : Nat) := ∀ w : WordXY, w.length ≠ n → f w = 0

lemma hg (a : XY) : Homog (genSeries a) 1 := by
  intro w h
  exact if_neg (by rintro rfl; exact h rfl)

lemma hs {f g : Series XY} {n} (p : Homog f n) (q : Homog g n) :
    Homog (subSeries f g) n := by
  intro w h
  simp [subSeries, p w h, q w h]

lemma hm {f g : Series XY} {n m} (p : Homog f n) (q : Homog g m) :
    Homog (mulSeries f g) (n+m) := by
  have len (w : WordXY) : ∀ t ∈ splits w, t.1.length + t.2.length = w.length := by
    induction w with
    | nil => simp [splits]
    | cons a w ih =>
      intro t ht
      simp only [splits, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨s,h,rfl⟩
      · simp
      · have := ih s h; simp; omega
  intro w h
  unfold mulSeries
  apply sz
  intro t ht
  have := len w t ht
  by_cases e : t.1.length = n
  · rw [q t.2 (by omega), mul_zero]
  · rw [p t.1 e, zero_mul]

lemma hb {f g : Series XY} {n m} (p : Homog f n) (q : Homog g m) :
    Homog (bracketSeries f g) (n+m) :=
  hs (hm p q) (Nat.add_comm m n ▸ hm q p)

def wt (w : WordY) := (encodeWord w).length

lemma wc (a : YIdx) (w : WordY) : wt (a :: w) = a.pred + 1 + wt w := by
  unfold wt
  rw [ec, List.length_append, List.length_replicate, List.length_cons]
  omega

lemma ws (u v : WordY) : ∀ w ∈ stuffle u v, wt w = wt u + wt v := by
  have e : wt [] = 0 := rfl
  induction u generalizing v with
  | nil => simp [stuffle, e]
  | cons a u ih =>
    induction v with
    | nil => simp [stuffle, e]
    | cons b v j =>
      intro w hw
      rw [stuffle] at hw
      simp only [List.mem_append, List.mem_map] at hw
      rcases hw with (⟨t,h,rfl⟩ | ⟨t,h,rfl⟩) | ⟨t,h,rfl⟩
      · rw [wc, ih _ _ h, wc a]; omega
      · rw [wc, j _ h, wc b]; omega
      · rw [wc, ih _ _ h, wc, wc]
        simp only [YIdx.add]; omega

lemma wp {f : Series XY} {n} (p : Homog f n) (w : WordY) (h : wt w ≠ n) :
    piY f w = 0 := by
  unfold piY addSeries piYtilde corrTerm
  rw [p _ h, zero_add]
  split
  · rename_i e
    simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq] at e
    have aux (u : WordY) (r : u.all (fun a => decide (a = y1)) = true) :
        wt u = u.length := by
      induction u with
      | nil => rfl
      | cons a u ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at r
        rw [wc, r.1, ih r.2]
        simp [y1, Nat.add_comm]
    rw [aux w e.2] at h
    rw [p _ (by simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega), zero_mul]
  · rfl

lemma small (w : WordY) (h : 0 < wt w) (k : wt w ≤ 2) :
    w = [y1] ∨ w = [y2] ∨ w = [y1,y1] := by
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons a w =>
    obtain ⟨i⟩ := a
    cases w with
    | nil =>
      simp only [wc] at k
      simp [y1, y2]; omega
    | cons b w =>
      obtain ⟨j⟩ := b
      cases w <;> simp only [wc] at k <;> simp [y1, y2] <;> omega

lemma test {f : Series XY} {n} (p : Homog f n) (hn : 0 < n) (k : n ≤ 3)
    (check : ∀ u v : WordY, (u = [y1] ∨ u = [y2] ∨ u = [y1,y1]) →
      (v = [y1] ∨ v = [y2] ∨ v = [y1,y1]) → wt u + wt v = n →
      deltaStuffle (piY f) (u,v) = 0) : IsPrimStuffle (piY f) := by
  have h0 := wp p [] (show 0 ≠ n by omega)
  change D stuffle _ = _
  funext ⟨u,v⟩
  cases u with
  | nil => simp [stl, addTensor, pureTensor, oneSeries, h0]
  | cons a u =>
    cases v with
    | nil => simp [str, addTensor, pureTensor, oneSeries, h0]
    | cons b v =>
      simp only [addTensor, pureTensor, oneSeries, mul_zero, zero_mul, add_zero]
      by_cases h : wt (a :: u) + wt (b :: v) = n
      · have x : 0 < wt (a :: u) := by rw [wc]; omega
        have y : 0 < wt (b :: v) := by rw [wc]; omega
        exact check _ _ (small _ x (by omega)) (small _ y (by omega)) h
      · unfold D
        apply sz
        intro w hw
        exact wp p w (by rw [ws _ _ _ hw]; exact h)

lemma examples : IsPrimStuffle (piY f2) ∧ IsPrimStuffle (piY f3) := by
  have p : Homog f2 2 := hb (hg XY.x) (hg XY.y)
  have q : Homog f3 3 := hs (hb (hg XY.x) p) (hb (hg XY.y) p)
  constructor
  · apply test p (by decide) (by decide)
    rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) h <;>
      first | exact False.elim (absurd h (by decide)) |
        simp only [deltaStuffle, stuffle, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, sumRat]
        decide +kernel
  · apply test q (by decide) (by decide)
    rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) h <;>
      first | exact False.elim (absurd h (by decide)) |
        simp only [deltaStuffle, stuffle, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, sumRat]
        decide +kernel

lemma bad : ¬ IsPrimStuffle (piYtilde f3) := by
  intro h
  have r := congrFun h ([y1],[y1,y1])
  exact absurd r (by
    simp only [deltaStuffle, stuffle, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, sumRat]
    decide +kernel)

lemma linear (d : Series α → Tensor α) (h : d oneSeries = pureTensor oneSeries oneSeries)
    (f : Series α) :
    ((d oneSeries, d f) = pureDualTensor (oneSeries,f) (oneSeries,f)) ↔
      d f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := by
  simp only [pureDualTensor, Prod.mk.injEq, h, true_and]
  rw [comm (pureTensor oneSeries f)]

end ShuffleProof

open ShuffleProof

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  have x : IsPrimShuffle lieX := shg XY.x
  have y : IsPrimShuffle lieY := shg XY.y
  have p : IsPrimShuffle f2 := bracket x y
  have q : IsPrimShuffle f3 := ShuffleProof.sub (bracket x p) (bracket y p)
  refine ⟨⟨sho, x, y, shm⟩, ⟨sto, stg, stm⟩, basis, ?_, ⟨vanish, pair, obstruction⟩,
    ⟨p, obstruction f2 p (by decide +kernel), examples.1⟩, ⟨q, bad, examples.2⟩⟩
  intro f
  refine ⟨linear deltaShuffle sho f, eds f, ?_⟩
  rw [eds]
  exact linear deltaStuffle sto (piY f)
