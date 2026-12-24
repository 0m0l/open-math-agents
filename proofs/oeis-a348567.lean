import OMAStatements.S_oeis_a348567
import Mathlib

open scoped BigOperators
open OMA.S_oeis_a348567

namespace SandpileProof
noncomputable section

def stepPath {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

def path {R : Type*} [AddCommMonoid R] {n : ℕ} (x : Fin n → R) (i : Fin n) : R := by
  classical
  exact ∑ j, if stepPath i j then x j else 0

def near {R : Type*} [AddCommMonoid R] {n : ℕ} (x : Cell n → R) (c : Cell n) : R := by
  classical
  exact ∑ d, if Adjacent c d then x d else 0

def lap {R : Type*} [Ring R] {n : ℕ} : (Cell n → R) →ₗ[R] (Cell n → R) where
  toFun x c := 4 * x c - near x c
  map_add' x y := by
    classical
    ext c
    change 4 * (x c + y c) - near (x + y) c = (4 * x c - near x c) + (4 * y c - near y c)
    have h : near (x + y) c = near x c + near y c := by
      unfold near
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : Adjacent c d <;> simp [hd]
    rw [h, mul_add]
    abel
  map_smul' r x := by
    classical
    ext c
    change 4 * (r * x c) - near (r • x) c = r * (4 * x c - near x c)
    have h : near (r • x) c = r * near x c := by
      unfold near
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : Adjacent c d <;> simp [hd, smul_eq_mul]
    rw [h, mul_sub]
    noncomm_ring

theorem lap_apply {R : Type*} [Ring R] {n : ℕ} (x : Cell n → R) (c : Cell n) :
    lap x c = 4 * x c - near x c := rfl

theorem adjacent_symm {n : ℕ} (c d : Cell n) : Adjacent c d ↔ Adjacent d c := by
  unfold Adjacent
  constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩

theorem adjacent_irrefl {n : ℕ} (c : Cell n) : ¬ Adjacent c c := by
  unfold Adjacent
  omega

theorem near_path {R : Type*} [AddCommMonoid R] {n : ℕ}
    (x : Cell n → R) (i j : Fin n) :
    near x (i,j) = path (fun t => x (i,t)) j + path (fun t => x (t,j)) i := by
  classical
  unfold near path
  have H (a b : Fin n) :
      (if Adjacent (i,j) (a,b) then x (a,b) else 0) =
      (if i = a then (if stepPath j b then x (a,b) else 0) else 0) +
      (if j = b then (if stepPath i a then x (a,b) else 0) else 0) := by
    by_cases ha : i = a <;> by_cases hb : j = b <;>
      simp_all [Adjacent, stepPath] <;> split_ifs <;> simp [*]
  rw [Fintype.sum_prod_type]
  simp_rw [H, Finset.sum_add_distrib]
  congr 1
  · have H' (a : Fin n) :
        (∑ b, if i = a then (if stepPath j b then x (a,b) else 0) else 0) =
        if i = a then ∑ b, (if stepPath j b then x (a,b) else 0) else 0 := by
      by_cases h : i = a <;> simp [h]
    simp_rw [H']
    simp [Finset.sum_ite_eq]
  · simp [Finset.sum_ite_eq]

theorem path_endpoint {R : Type*} [AddCommMonoid R] {n : ℕ}
    (x : ℕ → R) (h0 : x 0 = 0) (hn : x (n+1) = 0) (i : Fin n) :
    path (fun j => x (j.val+1)) i = x i.val + x (i.val+2) := by
  classical
  unfold path
  have H (j : Fin n) :
      (if stepPath i j then x (j.val + 1) else 0) =
      (if j.val + 1 = i.val then x (j.val + 1) else 0) +
      (if i.val + 1 = j.val then x (j.val + 1) else 0) := by
    unfold stepPath
    split_ifs <;> first | omega | simp only [add_zero, zero_add]
  simp_rw [H, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.val = 0
    · simp [hi, h0]
    · let j : Fin n := ⟨i.val-1, by omega⟩
      rw [Finset.sum_eq_single j]
      · have : j.val + 1 = i.val := by dsimp [j]; omega
        simp [this]
      · intro b _ hb
        have : b.val + 1 ≠ i.val := by
          intro h
          apply hb
          apply Fin.ext
          dsimp [j]
          omega
        simp [this]
      · simp
  · by_cases hi : i.val+1 = n
    · have h' : i.val+2 = n+1 := by omega
      rw [h', hn]
      apply Finset.sum_eq_zero
      intro b _
      have : i.val + 1 ≠ b.val := by have := b.isLt; omega
      simp [this]
    · let j : Fin n := ⟨i.val+1, by omega⟩
      rw [Finset.sum_eq_single j]
      · simp [j, Nat.add_assoc]
      · intro b _ hb
        have : i.val+1 ≠ b.val := by
          intro h
          apply hb
          exact Fin.ext h.symm
        simp [this]
      · simp

theorem path_mul_left {R : Type*} [CommRing R] {n : ℕ} (a : R)
    (x : Fin n → R) (i : Fin n) : path (fun j => a * x j) i = a * path x i := by
  classical
  unfold path
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : stepPath i j <;> simp [h]

theorem near_separable {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) (i j : Fin n) :
    near (fun c => x c.1 * y c.2) (i,j) =
      x i * path y j + y j * path x i := by
  rw [near_path]
  change path (fun t => x i * y t) j + path (fun t => x t * y j) i = _
  rw [path_mul_left]
  congr 1
  simp_rw [mul_comm _ (y j), path_mul_left]

def par (n i : ℕ) : ℤ := (i : ℤ) * ((n : ℤ) + 1 - i)

def weight {n : ℕ} (c : Cell n) : ℤ :=
  par n (c.1.val+1) * par n (c.2.val+1)

theorem par_pos {n : ℕ} (i : Fin n) : 0 < par n (i.val+1) := by
  have := i.isLt
  unfold par
  push_cast
  exact mul_pos (by omega) (by omega)

theorem weight_pos {n : ℕ} (c : Cell n) : 0 < weight c :=
  mul_pos (par_pos c.1) (par_pos c.2)

theorem lap_weight_pos {n : ℕ} (c : Cell n) : 0 < lap weight c := by
  rcases c with ⟨i,j⟩
  have h (k : Fin n) : path (fun t : Fin n => par n (t.val+1)) k =
      2 * par n (k.val+1) - 2 := by
    rw [path_endpoint (par n) (by simp [par]) (by simp [par])]
    unfold par
    push_cast
    ring
  rw [lap_apply]
  change 0 < 4 * (par n (i.val+1) * par n (j.val+1)) -
    near (fun c : Cell n => par n (c.1.val+1) * par n (c.2.val+1)) (i,j)
  rw [near_separable (fun t => par n (t.val+1)) (fun t => par n (t.val+1)), h, h]
  nlinarith [par_pos i, par_pos j]

def zconf {n : ℕ} (s : Config n) : Cell n → ℤ := fun c => s c

theorem zconf_injective {n : ℕ} : Function.Injective (zconf (n := n)) := by
  intro s t h
  funext c
  have he := congrFun h c
  unfold zconf at he
  exact_mod_cast he

def unitAt {n : ℕ} (c : Cell n) : Cell n → ℤ := fun d => if d = c then 1 else 0

theorem lap_unitAt {n : ℕ} (c d : Cell n) :
    lap (unitAt c) d = (if d = c then 4 else 0) - (if Adjacent c d then 1 else 0) := by
  classical
  rw [lap_apply]
  have h : near (unitAt c) d = if Adjacent c d then 1 else 0 := by
    unfold near
    rw [Finset.sum_eq_single c]
    · simp [unitAt, adjacent_symm d c]
    · intro b _ hb
      simp [unitAt, hb]
    · simp
  rw [h]
  by_cases hd : d = c <;> simp [unitAt, hd]

theorem z_topple {n : ℕ} {s : Config n} {c : Cell n} (hc : 4 ≤ s c) :
    zconf (topple c s) = zconf s - lap (unitAt c) := by
  classical
  funext d
  simp only [Pi.sub_apply, lap_unitAt]
  by_cases hd : d = c
  · subst d
    simp [zconf, topple, adjacent_irrefl, Nat.cast_sub hc]
  · simp [zconf, topple, hd]

theorem lap_pair {n : ℕ} (x y : Cell n → ℤ) :
    ∑ c, x c * lap y c = ∑ c, lap x c * y c := by
  classical
  simp only [lap_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    ring
  · unfold near
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : Adjacent c d
    · simp [h, (adjacent_symm c d).mp h]
    · simp [h, (adjacent_symm d c).not.mpr h]

theorem potential {n : ℕ} (s : Config n) : 0 ≤ ∑ c, weight c * zconf s c := by
  exact Finset.sum_nonneg fun c _ => mul_nonneg (weight_pos c).le (Int.natCast_nonneg _)

theorem stabilizes {n : ℕ} (s : Config n) : ∃ t, Reach s t ∧ Stable t := by
  classical
  let m (s : Config n) := (∑ c, weight c * zconf s c).toNat
  induction s using (measure m).wf.induction with
  | h s ih =>
    by_cases hs : Stable s
    · exact ⟨s, .refl, hs⟩
    · unfold Stable at hs
      push Not at hs
      obtain ⟨c,hc⟩ := hs
      let t := topple c s
      have ht : m t < m s := by
        have H : ∑ d, weight d * zconf t d =
            (∑ d, weight d * zconf s d) - lap weight c := by
          rw [z_topple hc]
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, lap_pair weight (unitAt c)]
          congr 1
          simp [unitAt, mul_ite, Finset.sum_ite_eq']
        have hlt : ∑ d, weight d * zconf t d < ∑ d, weight d * zconf s d := by
          rw [H]
          have := lap_weight_pos c
          omega
        have hn := potential t
        have hn' := potential s
        dsimp [m]
        omega
      obtain ⟨u, hu, hus⟩ := ih t ht
      exact ⟨u, .trans (.single ⟨c,hc,rfl⟩) hu, hus⟩

theorem near_mono {n : ℕ} {u v : Cell n → ℤ} (h : ∀ c, u c ≤ v c) (c : Cell n) :
    near u c ≤ near v c := by
  classical
  unfold near
  exact Finset.sum_le_sum fun d _ => by split_ifs <;> simp [h d]

theorem near_nonneg {n : ℕ} {u : Cell n → ℤ} (h : ∀ c, 0 ≤ u c) (c : Cell n) :
    0 ≤ near u c := by
  classical
  unfold near
  exact Finset.sum_nonneg fun d _ => by split_ifs <;> simp [h d]

theorem reach_script {n : ℕ} {s t : Config n} (h : Reach s t) :
    ∃ u : Cell n → ℤ, (∀ c, 0 ≤ u c) ∧ zconf t = zconf s - lap u ∧
      ∀ v : Cell n → ℤ, (∀ c, 0 ≤ v c) →
        (∀ c, (zconf s - lap v) c < 4) → ∀ c, u c ≤ v c := by
  classical
  induction h with
  | refl => exact ⟨0, fun _ => le_rfl, by simp, fun _ hv _ c => hv c⟩
  | @tail t w _ hstep ih =>
    obtain ⟨u, hu, htu, hmin⟩ := ih
    obtain ⟨c, hc, rfl⟩ := hstep
    refine ⟨u + unitAt c, ?_, ?_, ?_⟩
    · intro d
      change 0 ≤ u d + unitAt c d
      exact add_nonneg (hu d) (by unfold unitAt; split_ifs <;> omega)
    · rw [z_topple hc, htu, map_add]
      abel
    · intro v hv hs d
      have huv := hmin v hv hs
      by_cases hd : d = c
      · subst d
        have hnear := near_mono huv c
        have ht' := congrFun htu c
        simp only [Pi.sub_apply, lap_apply] at ht'
        have hs' := hs c
        simp only [Pi.sub_apply, lap_apply] at hs'
        have hc' : 4 ≤ zconf t c := by unfold zconf; exact_mod_cast hc
        have hle := huv c
        simp only [Pi.add_apply, unitAt]
        omega
      · simpa [unitAt, hd] using huv d

theorem zero_of_lap_nonpos {n : ℕ} {u : Cell n → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hl : ∀ c, lap u c ≤ 0) : u = 0 := by
  classical
  funext c
  change u c = 0
  by_contra hc
  have H : ∑ d, lap weight d * u d ≤ 0 := by
    rw [← lap_pair]
    exact Finset.sum_nonpos fun d _ => mul_nonpos_of_nonneg_of_nonpos (weight_pos d).le (hl d)
  have hc' : 0 < lap weight c * u c := mul_pos (lap_weight_pos c) (by have := hu c; omega)
  have hle : lap weight c * u c ≤ ∑ d, lap weight d * u d :=
    Finset.single_le_sum (f := fun d => lap weight d * u d)
      (fun d _ => mul_nonneg (lap_weight_pos d).le (hu d)) (Finset.mem_univ c)
  omega

theorem lap_injective {n : ℕ} : Function.Injective (lap (R := ℤ) (n := n)) := by
  have H (u : Cell n → ℤ) (h : lap u = 0) (c : Cell n) : u c ≤ 0 := by
    let x := fun d => max (u d) 0
    have hx : ∀ d, 0 ≤ x d := fun d => le_max_right _ _
    have hl (d : Cell n) : lap x d ≤ 0 := by
      by_cases hd : 0 ≤ u d
      · have hm := near_mono (fun d => le_max_left (u d) 0) d
        have hv : lap u d = 0 := congrFun h d
        rw [lap_apply] at hv ⊢
        change 4 * max (u d) 0 - near x d ≤ 0
        change near u d ≤ near x d at hm
        rw [max_eq_left hd]
        omega
      · rw [lap_apply]
        have hm := near_nonneg hx d
        change 4 * max (u d) 0 - near x d ≤ 0
        rw [max_eq_right (by omega)]
        omega
    have He : x c = 0 := congrFun (zero_of_lap_nonpos hx hl) c
    exact (le_max_left (u c) 0).trans He.le
  intro u v huv
  have hs : lap (u-v) = 0 := by rw [map_sub, huv, sub_self]
  have hs' : lap (v-u) = 0 := by rw [map_sub, huv, sub_self]
  funext c
  have h := H (u-v) hs c
  have h' := H (v-u) hs' c
  change u c - v c ≤ 0 at h
  change v c - u c ≤ 0 at h'
  omega

theorem stable_z {n : ℕ} {s : Config n} (h : Stable s) (c : Cell n) : zconf s c < 4 := by
  unfold zconf
  exact_mod_cast h c

theorem stabilize_unique {n : ℕ} {s t w : Config n} (ht : Reach s t) (hw : Reach s w)
    (hts : Stable t) (hws : Stable w) : t = w := by
  obtain ⟨u, hu, he, hm⟩ := reach_script ht
  obtain ⟨v, hv, hf, hn⟩ := reach_script hw
  have huv := hm v hv (hf ▸ stable_z hws)
  have hvu := hn u hu (he ▸ stable_z hts)
  have H : u = v := funext fun c => le_antisymm (huv c) (hvu c)
  exact zconf_injective (he.trans (H.symm ▸ hf.symm))

theorem recurrent_script_nonneg {n : ℕ} {s t : Config n} (hs : Recurrent s)
    (ht : Stable t) (v : Cell n → ℤ) (he : zconf s - zconf t = lap v) :
    ∀ c, 0 ≤ v c := by
  let d : Config n := fun c => (4 - 4 * v c).toNat
  obtain ⟨e, h⟩ := hs.2 d
  obtain ⟨u, hu, hx, hm⟩ := reach_script h
  have huv (c : Cell n) : 0 ≤ (u + v) c := by
    have hd : 4 - 4 * v c ≤ (d c : ℤ) := by
      dsimp [d]
      omega
    have hn := near_nonneg hu c
    have hxs := congrFun hx c
    simp only [Pi.sub_apply, lap_apply, zconf, Nat.cast_add] at hxs
    have hh := hs.1 c
    change s c < 4 at hh
    change 0 ≤ u c + v c
    omega
  have hy : zconf t = zconf (fun c => d c + e c) - lap (u + v) := by
    rw [map_add, ← he, ← sub_sub, ← hx]
    abel
  intro c
  have hh := hm (u + v) huv (hy ▸ stable_z ht) c
  change u c ≤ u c + v c at hh
  omega

theorem recurrent_unique {n : ℕ} {s t : Config n} (hs : Recurrent s) (ht : Recurrent t)
    (v : Cell n → ℤ) (he : zconf s - zconf t = lap v) : s = t := by
  have hneg : zconf t - zconf s = lap (-v) := by
    rw [map_neg, ← he, neg_sub]
  have h₁ := recurrent_script_nonneg hs ht.1 v he
  have h₂ := recurrent_script_nonneg ht hs.1 (-v) hneg
  have hv : v = 0 := by
    funext c
    have h := h₁ c
    have h' := h₂ c
    change 0 ≤ -v c at h'
    change v c = 0
    omega
  rw [hv, map_zero] at he
  exact zconf_injective (sub_eq_zero.mp he)

theorem large_charge {n : ℕ} (x y : Cell n → ℤ) :
    ∃ k : ℤ, 0 ≤ k ∧ ∀ c, y c ≤ (x + lap (k • (weight (n := n)))) c := by
  classical
  let k := ∑ d, max (y d - x d) 0
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨k, hk, fun c => ?_⟩
  have hle : max (y c - x c) 0 ≤ k :=
    Finset.single_le_sum (fun d _ => le_max_right (y d - x d) 0) (Finset.mem_univ c)
  have hpos : 1 ≤ lap weight c := lap_weight_pos c
  have hmul := mul_le_mul_of_nonneg_left hpos hk
  rw [map_smul]
  change y c ≤ x c + k * lap weight c
  omega

theorem max_recurrent (n : ℕ) : Recurrent (fun _ : Cell n => 3) := by
  refine ⟨fun _ => Nat.lt_succ_self 3, fun d => ?_⟩
  obtain ⟨k, hk, hlarge⟩ := large_charge (fun _ => 3) (zconf d)
  let v : Cell n → ℤ := k • weight
  let x : Cell n → ℤ := (fun _ => 3) + lap v
  let e : Config n := fun c => (x c - zconf d c).toNat
  let s : Config n := fun c => d c + e c
  have hs : zconf s = x := by
    funext c
    have h := hlarge c
    change zconf d c ≤ x c at h
    change (d c : ℤ) + (↑((x c - zconf d c).toNat) : ℤ) = x c
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    simp [zconf]
  obtain ⟨t, ht, hts⟩ := stabilizes s
  obtain ⟨u, _, he, hm⟩ := reach_script ht
  have hv : ∀ c, 0 ≤ v c := fun c => mul_nonneg hk (weight_pos c).le
  have hcancel : zconf s - lap v = (fun _ => 3) := by
    rw [hs]
    exact add_sub_cancel_right _ _
  have huv := hm v hv (fun c => by rw [hcancel]; norm_num)
  have ht' : zconf t = (fun _ => 3) + lap (v - u) := by
    rw [he, hs, map_sub]
    unfold x
    abel
  have hz : v - u = 0 := zero_of_lap_nonpos (fun c => sub_nonneg.mpr (huv c)) (by
    intro c
    have hh := congrFun ht' c
    have hs' := stable_z hts c
    simp only [Pi.add_apply] at hh
    omega)
  rw [hz, map_zero, add_zero] at ht'
  have H : t = fun _ => 3 := zconf_injective ht'
  exact ⟨e, H ▸ ht⟩

theorem recurrent_of_high {n : ℕ} {s t : Config n} (hs : ∀ c, 3 ≤ s c)
    (ht : Reach s t) (hts : Stable t) : Recurrent t := by
  refine ⟨hts, fun d => ?_⟩
  obtain ⟨e, h⟩ := (max_recurrent n).2 d
  refine ⟨fun c => e c + (s c - 3), ?_⟩
  have H {a b : Config n} (h : Reach a b) (f : Config n) :
      Reach (fun c => a c + f c) (fun c => b c + f c) := by
    induction h with
    | refl => exact .refl
    | @tail a b _ hstep ih =>
      obtain ⟨c,hc,rfl⟩ := hstep
      refine .tail ih ⟨c, by change 4 ≤ a c + f c; omega, ?_⟩
      funext j
      simp only [topple]
      by_cases hj : j = c
      · subst j
        simp [adjacent_irrefl]
        omega
      · simp only [if_neg hj, Nat.sub_zero]
        omega
  have hh := H h (fun c => s c - 3)
  have h' : (fun c => 3 + (s c - 3)) = s := by
    funext c
    have := hs c
    omega
  rw [h'] at hh
  have hfull : Reach (fun c => (d c + e c) + (s c - 3)) t := hh.trans ht
  simpa only [Nat.add_assoc] using hfull

def middle (n : ℕ) := (n+1)/2

def left {n : ℕ} (i : Fin (middle n)) : Fin n :=
  ⟨i.val, by have := i.isLt; unfold middle at *; omega⟩

def fold {n : ℕ} (i : Fin n) : Fin (middle n) :=
  ⟨min i.val i.rev.val, by
    have := i.isLt
    simp only [Fin.val_rev]
    unfold middle
    omega⟩

theorem fold_rev {n : ℕ} (i : Fin n) : fold i.rev = fold i := by
  apply Fin.ext
  change min i.rev.val i.rev.rev.val = min i.val i.rev.val
  rw [Fin.rev_rev, min_comm]

theorem fold_left {n : ℕ} (i : Fin (middle n)) : fold (left i) = i := by
  apply Fin.ext
  change min i.val (left i).rev.val = i.val
  have := i.isLt
  simp only [Fin.val_rev, left]
  unfold middle at *
  omega

theorem left_fold {n : ℕ} (i : Fin n) : left (fold i) = i ∨ left (fold i) = i.rev := by
  by_cases h : i.val ≤ i.rev.val
  · left
    apply Fin.ext
    exact min_eq_left h
  · right
    apply Fin.ext
    exact min_eq_right (by omega)

abbrev Tri (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≤ ij.2}

def orderedPair {m : ℕ} (a b : Fin m) : Tri m :=
  ⟨(min a b, max a b), (min_le_left _ _).trans (le_max_left _ _)⟩

def orbit {n : ℕ} (c : Cell n) : Tri (middle n) := orderedPair (fold c.1) (fold c.2)

def repr {n : ℕ} (p : Tri (middle n)) : Cell n := (left p.val.1, left p.val.2)

theorem orbit_repr {n : ℕ} (p : Tri (middle n)) : orbit (repr p) = p := by
  apply Subtype.ext
  simp [orbit, orderedPair, repr, fold_left, min_eq_left p.property, max_eq_right p.property]

theorem orbit_turn {n : ℕ} (c : Cell n) : orbit (quarterTurn c) = orbit c := by
  apply Subtype.ext
  simp [orbit, orderedPair, quarterTurn, fold_rev, min_comm, max_comm]

theorem orbit_reflect {n : ℕ} (c : Cell n) : orbit (reflect c) = orbit c := by
  apply Subtype.ext
  simp [orbit, orderedPair, reflect, min_comm, max_comm]

def Sym {R : Type*} {n : ℕ} (x : Cell n → R) : Prop :=
  (∀ c, x (quarterTurn c) = x c) ∧ ∀ c, x (reflect c) = x c

theorem symm_first {R : Type*} {n : ℕ} {x : Cell n → R} (h : Sym x) (i j : Fin n) :
    x (i.rev,j) = x (i,j) :=
  (h.2 (quarterTurn (i,j))).trans (h.1 (i,j))

theorem symm_second {R : Type*} {n : ℕ} {x : Cell n → R} (h : Sym x) (i j : Fin n) :
    x (i,j.rev) = x (i,j) := (h.1 (reflect (i,j))).trans (h.2 (i,j))

theorem sym_repr {R : Type*} {n : ℕ} {x : Cell n → R} (h : Sym x) (c : Cell n) :
    x (repr (orbit c)) = x c := by
  rcases c with ⟨i,j⟩
  have hi (k : Fin n) : x (left (fold i), k) = x (i,k) := by
    rcases left_fold i with H | H
    · rw [H]
    · rw [H, symm_first h]
  have hj : x (i, left (fold j)) = x (i,j) := by
    rcases left_fold j with H | H
    · rw [H]
    · rw [H, symm_second h]
  by_cases H : fold i ≤ fold j
  · simpa [repr, orbit, orderedPair, min_eq_left H, max_eq_right H] using
      (hi (left (fold j))).trans hj
  · have H' : fold j ≤ fold i := le_of_not_ge H
    simpa [repr, orbit, orderedPair, reflect, min_eq_right H', max_eq_left H'] using
      (h.2 (left (fold i), left (fold j))).trans ((hi (left (fold j))).trans hj)

def turnEquiv (n : ℕ) : Cell n ≃ Cell n where
  toFun := quarterTurn
  invFun c := (c.2.rev,c.1)
  left_inv c := by simp [quarterTurn]
  right_inv c := by simp [quarterTurn]

def swapEquiv (n : ℕ) : Cell n ≃ Cell n := Equiv.prodComm _ _

theorem adjacent_turn {n : ℕ} (c d : Cell n) :
    Adjacent (quarterTurn c) (quarterTurn d) ↔ Adjacent c d := by
  have hrev : c.1.rev = d.1.rev ↔ c.1 = d.1 := Fin.rev_involutive.injective.eq_iff
  have hpath : stepPath c.1.rev d.1.rev ↔ stepPath c.1 d.1 := by
    unfold stepPath
    simp only [Fin.val_rev]
    have := c.1.isLt
    have := d.1.isLt
    omega
  change (c.2 = d.2 ∧ stepPath c.1.rev d.1.rev) ∨
    (c.1.rev = d.1.rev ∧ stepPath c.2 d.2) ↔ _
  rw [hrev, hpath, or_comm]
  rfl

theorem adjacent_reflect {n : ℕ} (c d : Cell n) :
    Adjacent (reflect c) (reflect d) ↔ Adjacent c d := or_comm

theorem near_permute {R : Type*} [AddCommMonoid R] {n : ℕ} (e : Cell n ≃ Cell n)
    (he : ∀ c d, Adjacent (e c) (e d) ↔ Adjacent c d) (x : Cell n → R) (c : Cell n) :
    near x (e c) = near (x ∘ e) c := by
  classical
  unfold near
  rw [← e.sum_comp (fun d => if Adjacent (e c) d then x d else 0)]
  apply Finset.sum_congr rfl
  intro d _
  simp [he]

theorem lap_permute {R : Type*} [Ring R] {n : ℕ} (e : Cell n ≃ Cell n)
    (he : ∀ c d, Adjacent (e c) (e d) ↔ Adjacent c d) (x : Cell n → R) :
    lap (x ∘ e) = lap x ∘ e := by
  funext c
  simp [lap_apply, Function.comp_apply, near_permute e he]

theorem lap_sym {R : Type*} [Ring R] {n : ℕ} {x : Cell n → R} (h : Sym x) :
    Sym (lap x) := by
  constructor <;> intro c
  · have hh : x ∘ turnEquiv n = x := funext h.1
    have H := congrFun (lap_permute (turnEquiv n) adjacent_turn x) c
    rw [hh] at H
    exact H.symm
  · have hh : x ∘ swapEquiv n = x := funext h.2
    have H := congrFun (lap_permute (swapEquiv n) adjacent_reflect x) c
    rw [hh] at H
    exact H.symm

def foldLap {R : Type*} [Ring R] (n : ℕ) :
    (Tri (middle n) → R) →ₗ[R] (Tri (middle n) → R) where
  toFun x := lap (x ∘ orbit) ∘ repr
  map_add' x y := by
    change lap ((x ∘ orbit) + (y ∘ orbit)) ∘ repr = _
    rw [map_add]
    rfl
  map_smul' k x := by
    change lap (k • (x ∘ orbit)) ∘ repr = _
    rw [map_smul]
    rfl

theorem extend_sym {R : Type*} {n : ℕ} (x : Tri (middle n) → R) :
    Sym (x ∘ orbit) := ⟨fun c => congrArg x (orbit_turn c), fun c => congrArg x (orbit_reflect c)⟩

theorem foldLap_extend {R : Type*} [Ring R] {n : ℕ} (x : Tri (middle n) → R) :
    foldLap n x ∘ orbit = lap (x ∘ orbit) := funext (sym_repr (lap_sym (extend_sym x)))

theorem foldLap_injective (n : ℕ) : Function.Injective (foldLap (R := ℤ) n) := by
  intro x y he
  have H := congrArg (fun z : Tri (middle n) → ℤ => z ∘ orbit) he
  rw [foldLap_extend, foldLap_extend] at H
  have H' := lap_injective H
  funext p
  simpa [orbit_repr, Function.comp_def] using congrFun H' (repr p)

theorem reach_perm {n : ℕ} (e : Cell n ≃ Cell n)
    (he : ∀ c d, Adjacent (e c) (e d) ↔ Adjacent c d)
    {s t : Config n} (h : Reach s t) : Reach (s ∘ e) (t ∘ e) := by
  classical
  induction h with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
    obtain ⟨c, hc, rfl⟩ := hstep
    refine .tail ih ⟨e.symm c, ?_, ?_⟩
    · simpa [Function.comp_def] using hc
    · funext d
      have ha := he (e.symm c) d
      have hh : e d = c ↔ d = e.symm c := (e.eq_symm_apply).symm
      simp only [Equiv.apply_symm_apply] at ha
      simp [topple, ha, hh]

theorem stable_sym {n : ℕ} {s t : Config n} (hs : Sym s) (h : Reach s t) (ht : Stable t) :
    Sym t := by
  have H (e : Cell n ≃ Cell n) (he : ∀ c d, Adjacent (e c) (e d) ↔ Adjacent c d)
      (hx : s ∘ e = s) : t ∘ e = t := by
    have hh := reach_perm e he h
    rw [hx] at hh
    exact stabilize_unique hh h (fun c => ht (e c)) ht
  exact ⟨fun c => congrFun (H (turnEquiv n) adjacent_turn (funext hs.1)) c,
    fun c => congrFun (H (swapEquiv n) adjacent_reflect (funext hs.2)) c⟩

theorem symm_script {n : ℕ} {u : Cell n → ℤ} (h : Sym (lap u)) : Sym u := by
  have H (e : Cell n ≃ Cell n) (he : ∀ c d, Adjacent (e c) (e d) ↔ Adjacent c d)
      (hx : lap u ∘ e = lap u) : u ∘ e = u :=
    lap_injective ((lap_permute e he u).trans hx)
  exact ⟨fun c => congrFun (H (turnEquiv n) adjacent_turn (funext h.1)) c,
    fun c => congrFun (H (swapEquiv n) adjacent_reflect (funext h.2)) c⟩

theorem weight_sym {n : ℕ} : Sym (weight (n := n)) := by
  have H (i : Fin n) : par n (i.rev.val+1) = par n (i.val+1) := by
    have hi := i.isLt
    have hv : (i.rev.val : ℤ) + i.val + 1 = n := by simp [Fin.val_rev]; omega
    unfold par
    push_cast
    calc
      _ = ((n : ℤ) - i.val) * (i.val + 1) := by
        congr 1 <;> omega
      _ = _ := by ring
  exact ⟨fun c => by
    change par n (c.2.val+1) * par n (c.1.rev.val+1) = _
    rw [H]
    exact mul_comm _ _,
    fun c => by simp [reflect, weight, mul_comm]⟩

abbrev Lattice (n : ℕ) := LinearMap.range (foldLap (R := ℤ) n)
abbrev SymRecurrent (n : ℕ) := {s : Config n // Recurrent s ∧ FullySymmetric s}

def classOf {n : ℕ} (s : SymRecurrent n) : (Tri (middle n) → ℤ) ⧸ Lattice n :=
  Submodule.Quotient.mk (zconf s.val ∘ repr)

theorem classOf_injective {n : ℕ} : Function.Injective (classOf (n := n)) := by
  intro s t h
  obtain ⟨w, hw⟩ := ((Submodule.Quotient.eq (Lattice n)).mp h)
  apply Subtype.ext
  apply recurrent_unique s.property.1 t.property.1 (w ∘ orbit)
  have hs : Sym (zconf s.val) := ⟨fun c => congrArg Int.ofNat (s.property.2.1 c),
    fun c => congrArg Int.ofNat (s.property.2.2 c)⟩
  have ht : Sym (zconf t.val) := ⟨fun c => congrArg Int.ofNat (t.property.2.1 c),
    fun c => congrArg Int.ofNat (t.property.2.2 c)⟩
  rw [← foldLap_extend]
  funext c
  have hh := congrFun hw (orbit c)
  change foldLap n w (orbit c) =
    zconf s.val (repr (orbit c)) - zconf t.val (repr (orbit c)) at hh
  rw [sym_repr hs, sym_repr ht] at hh
  exact hh.symm

theorem classOf_surjective {n : ℕ} : Function.Surjective (classOf (n := n)) := by
  intro q
  obtain ⟨y, rfl⟩ := (Lattice n).mkQ_surjective q
  let x : Cell n → ℤ := y ∘ orbit
  obtain ⟨k, _, hk⟩ := large_charge x (fun _ => 3)
  let v : Cell n → ℤ := k • weight
  let s : Config n := fun c => ((x + lap v) c).toNat
  have hhigh (c : Cell n) : 3 ≤ (x + lap v) c := hk c
  have hs : zconf s = x + lap v := funext fun c => Int.toNat_of_nonneg (by have := hhigh c; omega)
  have hh (c : Cell n) (d : Cell n) (hx : x c = x d) (hv : lap v c = lap v d) : s c = s d := by
    change (x c + lap v c).toNat = (x d + lap v d).toNat
    rw [hx, hv]
  have hv : Sym v := ⟨fun c => congrArg (k * ·) (weight_sym.1 c),
    fun c => congrArg (k * ·) (weight_sym.2 c)⟩
  have hss : Sym s := ⟨fun c => hh _ _ ((extend_sym y).1 c) ((lap_sym hv).1 c),
    fun c => hh _ _ ((extend_sym y).2 c) ((lap_sym hv).2 c)⟩
  obtain ⟨t, ht, hts⟩ := stabilizes s
  have htr := recurrent_of_high (fun c => by
    have h := hhigh c
    rw [← hs] at h
    unfold zconf at h
    exact_mod_cast h) ht hts
  have htsym := stable_sym hss ht hts
  refine ⟨⟨t,htr,htsym⟩, (Submodule.Quotient.eq (Lattice n)).mpr ?_⟩
  obtain ⟨u, _, hu, _⟩ := reach_script ht
  have hu' : zconf t = x + lap (v-u) := by rw [hu, hs, map_sub]; abel
  have hsym : Sym (v-u) := symm_script (by
    constructor <;> intro c
    · have h₁ := congrFun hu' (quarterTurn c)
      have h₂ := congrFun hu' c
      have h₃ := (extend_sym y).1 c
      have h₄ := congrArg Int.ofNat (htsym.1 c)
      change x (quarterTurn c) = x c at h₃
      change zconf t (quarterTurn c) = zconf t c at h₄
      simp only [Pi.add_apply] at h₁ h₂
      omega
    · have h₁ := congrFun hu' (reflect c)
      have h₂ := congrFun hu' c
      have h₃ := (extend_sym y).2 c
      have h₄ := congrArg Int.ofNat (htsym.2 c)
      change x (reflect c) = x c at h₃
      change zconf t (reflect c) = zconf t c at h₄
      simp only [Pi.add_apply] at h₁ h₂
      omega)
  refine ⟨(v-u) ∘ repr, ?_⟩
  have H : ((v-u) ∘ repr) ∘ orbit = v-u := funext (sym_repr hsym)
  funext p
  change (lap (((v-u) ∘ repr) ∘ orbit)) (repr p) = zconf t (repr p) - y p
  rw [H, hu']
  simp [x, orbit_repr]

theorem count_det (n : ℕ) : a n = (LinearMap.det (foldLap (R := ℤ) n)).natAbs := by
  rw [a, ← Nat.card_coe_set_eq]
  let e := LinearEquiv.ofInjective (foldLap (R := ℤ) n) (foldLap_injective n)
  have H : (Lattice n).subtype ∘ₗ ((e.toAddEquiv : _ →+ _).toIntLinearMap) =
      foldLap (R := ℤ) n := rfl
  change Nat.card (SymRecurrent n) = _
  rw [Nat.card_congr (Equiv.ofBijective classOf ⟨classOf_injective, classOf_surjective⟩)]
  exact H ▸ (Submodule.natAbs_det_equiv (Lattice n) e.toAddEquiv).symm

theorem determinant_cast (n : ℕ) :
    (↑(LinearMap.det (foldLap (R := ℤ) n)) : ℝ) = LinearMap.det (foldLap (R := ℝ) n) := by
  classical
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ _), ← LinearMap.det_toMatrix (Pi.basisFun ℝ _)]
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  change ((lap (Pi.single j (1 : ℤ) ∘ orbit) (repr i) : ℤ) : ℝ) =
    lap (Pi.single j (1 : ℝ) ∘ orbit) (repr i)
  simp only [lap_apply, near, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  have H (c : Tri (middle n)) : (((Pi.single j (1 : ℤ) : Tri (middle n) → ℤ) c : ℤ) : ℝ) = (Pi.single j (1 : ℝ) : Tri (middle n) → ℝ) c := by
    by_cases h : c = j <;> simp [h, Pi.single_eq_of_ne]
  simp only [Function.comp_apply, H]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [H]

def angle (n : ℕ) (h : Fin (middle n)) : ℝ :=
  (2 * (h.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)

def wave (n : ℕ) (h : Fin (middle n)) (k : ℕ) : ℝ :=
  Real.sin ((k : ℝ) * angle n h)

def mode (n : ℕ) (h : Fin (middle n)) (i : Fin n) : ℝ :=
  wave n h (i.val+1)

def oscillation (n : ℕ) (h : Fin (middle n)) : ℝ := 2 * Real.cos (angle n h)

theorem angle_pos {n : ℕ} (h : Fin (middle n)) : 0 < angle n h := by
  unfold angle
  positivity

theorem angle_lt_pi {n : ℕ} (h : Fin (middle n)) : angle n h < Real.pi := by
  unfold angle
  rw [div_lt_iff₀ (by positivity)]
  have he : 2 * (h.val : ℝ) + 1 < (n : ℝ) + 1 := by
    have hh := h.isLt
    unfold middle at hh
    have : 2 * h.val + 1 < n + 1 := by omega
    exact_mod_cast this
  nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr he) Real.pi_pos]

theorem angle_inj (n : ℕ) : Function.Injective (oscillation n) := by
  have H (a b : Fin (middle n)) (h : a < b) : oscillation n b < oscillation n a := by
    have hab : angle n a < angle n b := by
      unfold angle
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ Real.pi_pos
      have hh : (a.val : ℝ) < b.val := by exact_mod_cast (Fin.lt_def.mp h)
      linarith
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos a).le (angle_lt_pi b).le hab
    unfold oscillation
    linarith
  exact (show StrictAnti (oscillation n) from fun _ _ hab => H _ _ hab).injective

theorem wave_last {n : ℕ} (h : Fin (middle n)) : wave n h (n+1) = 0 := by
  have H : ((n+1 : ℕ) : ℝ) * angle n h = ((2*h.val+1 : ℕ) : ℝ) * Real.pi := by
    unfold angle
    push_cast
    field_simp
  rw [wave, H, Real.sin_nat_mul_pi]

theorem mode_rev {n : ℕ} (h : Fin (middle n)) (i : Fin n) : mode n h i.rev = mode n h i := by
  have hi := i.isLt
  have hr : (i.rev.val : ℝ) + i.val + 1 = n := by
    have : i.rev.val + i.val + 1 = n := by simp [Fin.val_rev]; omega
    exact_mod_cast this
  have H : ((i.rev.val+1 : ℕ) : ℝ) * angle n h =
      ((2*h.val+1 : ℕ) : ℝ) * Real.pi - ((i.val+1 : ℕ) : ℝ) * angle n h := by
    have he : ((n : ℝ)+1) * angle n h = ((2*h.val+1 : ℕ) : ℝ) * Real.pi := by
      unfold angle
      push_cast
      field_simp
    rw [← he]
    push_cast
    linear_combination angle n h * hr
  rw [mode, wave, H, Real.sin_nat_mul_pi_sub]
  have hp : (-1 : ℝ) ^ (2 * h.val + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hp]
  simp [mode, wave]

theorem path_mode {n : ℕ} (h : Fin (middle n)) (i : Fin n) :
    path (mode n h) i = oscillation n h * mode n h i := by
  change path (fun j => wave n h (j.val+1)) i = _
  rw [path_endpoint (wave n h) (by simp [wave]) (wave_last h)]
  unfold mode wave oscillation
  push_cast
  have H₁ : (i.val : ℝ) * angle n h = (i.val + 1 : ℝ) * angle n h - angle n h := by ring
  have H₂ : (i.val + 2 : ℝ) * angle n h = (i.val + 1 : ℝ) * angle n h + angle n h := by ring
  rw [H₁, H₂, Real.sin_sub, Real.sin_add]
  ring

def halfPath (n : ℕ) : (Fin (middle n) → ℝ) →ₗ[ℝ] (Fin (middle n) → ℝ) where
  toFun x i := path (x ∘ fold) (left i)
  map_add' x y := by
    classical
    funext i
    change path ((x + y) ∘ fold) (left i) = path (x ∘ fold) (left i) + path (y ∘ fold) (left i)
    unfold path
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  map_smul' a x := by
    funext i
    exact path_mul_left a (x ∘ fold) (left i)

def halfMode (n : ℕ) (h : Fin (middle n)) : Fin (middle n) → ℝ := mode n h ∘ left

theorem halfMode_extend {n : ℕ} (h : Fin (middle n)) :
    halfMode n h ∘ fold = mode n h := by
  funext i
  change mode n h (left (fold i)) = mode n h i
  rcases left_fold i with H | H
  · rw [H]
  · rw [H, mode_rev]

theorem halfMode_independent (n : ℕ) : LinearIndependent ℝ (halfMode n) := by
  apply Module.End.eigenvectors_linearIndependent' (halfPath n) (oscillation n) (angle_inj n)
  intro h
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    change path (halfMode n h ∘ fold) (left i) = oscillation n h * mode n h (left i)
    rw [halfMode_extend, path_mode]
  · intro H
    let i : Fin (middle n) := ⟨0, Nat.zero_lt_of_lt h.isLt⟩
    have hh := congrFun H i
    change Real.sin ((↑(0+1 : ℕ) : ℝ) * angle n h) = 0 at hh
    simp at hh
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (angle_pos h) (angle_lt_pi h))) hh

def halfBasis (n : ℕ) : Module.Basis (Fin (middle n)) ℝ (Fin (middle n) → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (halfMode n) (halfMode_independent n)
    (by simp)

theorem halfBasis_apply (n : ℕ) (h : Fin (middle n)) : halfBasis n h = halfMode n h := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) h

def triMode (n : ℕ) (p : Tri (middle n)) (q : Tri (middle n)) : ℝ :=
  halfMode n p.val.1 q.val.1 * halfMode n p.val.2 q.val.2 +
  halfMode n p.val.2 q.val.1 * halfMode n p.val.1 q.val.2

theorem triMode_eval (n : ℕ) (p : Tri (middle n)) (a b : Fin (middle n)) :
    triMode n p (orderedPair a b) =
      halfMode n p.val.1 a * halfMode n p.val.2 b +
      halfMode n p.val.2 a * halfMode n p.val.1 b := by
  by_cases h : a ≤ b
  · simp [triMode, orderedPair, min_eq_left h, max_eq_right h]
  · have H : b ≤ a := le_of_not_ge h
    simp [triMode, orderedPair, min_eq_right H, max_eq_left H]
    ring

def triSlice (n : ℕ) (b : Fin (middle n)) :
    (Tri (middle n) → ℝ) →ₗ[ℝ] (Fin (middle n) → ℝ) :=
  LinearMap.pi fun a => LinearMap.proj (orderedPair a b)

def halfCoeff (n : ℕ) (a : Fin (middle n)) : (Fin (middle n) → ℝ) →ₗ[ℝ] ℝ :=
  (Finsupp.lapply a).comp (halfBasis n).repr.toLinearMap

def triCoeff (n : ℕ) (a b : Fin (middle n)) : (Tri (middle n) → ℝ) →ₗ[ℝ] ℝ :=
  (halfCoeff n b).comp (LinearMap.pi fun k => (halfCoeff n a).comp (triSlice n k))

theorem halfCoeff_mode (n : ℕ) (a h : Fin (middle n)) :
    halfCoeff n a (halfMode n h) = if h = a then 1 else 0 := by
  change (halfBasis n).repr (halfMode n h) a = _
  rw [← halfBasis_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

theorem triCoeff_mode (n : ℕ) (a b : Fin (middle n)) (p : Tri (middle n)) :
    triCoeff n a b (triMode n p) =
      (if p.val.1 = a then 1 else 0) * (if p.val.2 = b then 1 else 0) +
      (if p.val.2 = a then 1 else 0) * (if p.val.1 = b then 1 else 0) := by
  have H (k : Fin (middle n)) :
      triSlice n k (triMode n p) =
        halfMode n p.val.2 k • halfMode n p.val.1 +
        halfMode n p.val.1 k • halfMode n p.val.2 := by
    funext j
    change triMode n p (orderedPair j k) = _
    rw [triMode_eval]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change halfCoeff n b (fun k => halfCoeff n a (triSlice n k (triMode n p))) = _
  have K : (fun k => halfCoeff n a (triSlice n k (triMode n p))) =
      (if p.val.1 = a then (1 : ℝ) else 0) • halfMode n p.val.2 +
      (if p.val.2 = a then (1 : ℝ) else 0) • halfMode n p.val.1 := by
    funext k
    simp only [H, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, halfCoeff_mode]
    ring
  rw [K, map_add, map_smul, map_smul, halfCoeff_mode, halfCoeff_mode]
  rfl

theorem triMode_independent (n : ℕ) : LinearIndependent ℝ (triMode n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have H := congrArg (triCoeff n p.val.1 p.val.2) hg
  rw [map_sum, map_zero] at H
  simp only [map_smul, smul_eq_mul] at H
  rw [Finset.sum_eq_single p] at H
  · rw [triCoeff_mode] at H
    by_cases h : p.val.1 = p.val.2
    · simp [h] at H
      linarith
    · simpa [h, Ne.symm h] using H
  · intro q _ hqp
    have H₁ : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := by
      rintro ⟨h₁,h₂⟩
      exact hqp (Subtype.ext (Prod.ext h₁ h₂))
    have H₂ : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := by
      rintro ⟨h₁,h₂⟩
      have hh := q.property
      rw [h₁,h₂] at hh
      have he := le_antisymm hh p.property
      exact hqp (Subtype.ext (Prod.ext (h₂.trans he) (h₁.trans he.symm)))
    rw [triCoeff_mode]
    split_ifs <;> simp_all
  · simp

def triBasis (n : ℕ) : Module.Basis (Tri (middle n)) ℝ (Tri (middle n) → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (triMode n) (triMode_independent n) (by simp)

theorem triBasis_apply (n : ℕ) (p : Tri (middle n)) : triBasis n p = triMode n p :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) p

def eigenvalue (n : ℕ) (p : Tri (middle n)) : ℝ :=
  4 - oscillation n p.val.1 - oscillation n p.val.2

theorem full_mode_eigen (n : ℕ) (a b : Fin (middle n)) :
    lap (fun c : Cell n => mode n a c.1 * mode n b c.2) =
      (4 - oscillation n a - oscillation n b) • (fun c : Cell n => mode n a c.1 * mode n b c.2) := by
  funext c
  rcases c with ⟨i,j⟩
  rw [lap_apply, near_separable (mode n a) (mode n b), path_mode, path_mode]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem triMode_extend (n : ℕ) (p : Tri (middle n)) :
    triMode n p ∘ orbit = (fun c => mode n p.val.1 c.1 * mode n p.val.2 c.2) +
      (fun c : Cell n => mode n p.val.2 c.1 * mode n p.val.1 c.2) := by
  funext c
  change triMode n p (orderedPair (fold c.1) (fold c.2)) = _
  rw [triMode_eval]
  have H (h : Fin (middle n)) (i : Fin n) : halfMode n h (fold i) = mode n h i :=
    congrFun (halfMode_extend h) i
  simp [H]

theorem triMode_eigen (n : ℕ) (p : Tri (middle n)) :
    foldLap n (triMode n p) = eigenvalue n p • triMode n p := by
  have H := foldLap_extend (triMode n p)
  rw [triMode_extend, map_add, full_mode_eigen, full_mode_eigen] at H
  have hab : 4 - oscillation n p.val.2 - oscillation n p.val.1 = eigenvalue n p := by
    unfold eigenvalue
    ring
  rw [hab] at H
  have H' : (foldLap n (triMode n p)) ∘ orbit = (eigenvalue n p • triMode n p) ∘ orbit := by
    rw [H]
    change _ = eigenvalue n p • (triMode n p ∘ orbit)
    rw [triMode_extend, smul_add]
    rfl
  funext q
  simpa only [Function.comp_apply, orbit_repr] using congrFun H' (repr q)

theorem det_eigenvalues (n : ℕ) : LinearMap.det (foldLap (R := ℝ) n) = ∏ p, eigenvalue n p := by
  classical
  rw [← LinearMap.det_toMatrix (triBasis n)]
  have H : LinearMap.toMatrix (triBasis n) (triBasis n) (foldLap n) =
      Matrix.diagonal (eigenvalue n) := by
    ext i j
    rw [LinearMap.toMatrix_apply, triBasis_apply, triMode_eigen, ← triBasis_apply, map_smul,
      Module.Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [H, Matrix.det_diagonal]

theorem eigenvalue_pos (n : ℕ) (p : Tri (middle n)) : 0 < eigenvalue n p := by
  have H (h : Fin (middle n)) : Real.cos (angle n h) < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (angle_lt_pi h).le (angle_pos h)
  unfold eigenvalue oscillation
  linarith [H p.val.1, H p.val.2]

def factor (n h k : ℕ) : ℝ :=
  4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
    2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))

theorem eigenvalue_factor (n : ℕ) (p : Tri (middle n)) :
    eigenvalue n p = factor n (p.val.1.val + 1) (p.val.2.val + 1) := by
  unfold eigenvalue oscillation angle factor
  push_cast
  ring_nf

theorem prod_eigenvalue (n : ℕ) :
    (∏ p, eigenvalue n p) =
      ∏ h ∈ Finset.Icc 1 (middle n), ∏ k ∈ Finset.Icc h (middle n), factor n h k := by
  classical
  rw [Finset.prod_sigma' (σ := fun _ : ℕ => ℕ)]
  let f (p : Tri (middle n)) : Σ _ : ℕ, ℕ := ⟨p.val.1.val + 1, p.val.2.val + 1⟩
  refine Finset.prod_bij (fun p _ => f p) ?_ ?_ ?_ ?_
  · intro p _
    have hp : p.val.1.val ≤ p.val.2.val := p.property
    have h₁ := p.val.1.isLt
    have h₂ := p.val.2.isLt
    simp only [f, Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro p _ q _ h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun q : Σ _ : ℕ, ℕ => q.2) h
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · change p.val.1.val + 1 = q.val.1.val + 1 at h₁
      omega
    · change p.val.2.val + 1 = q.val.2.val + 1 at h₂
      omega
  · rintro ⟨h,k⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hk
    let i : Fin (middle n) := ⟨h - 1, by omega⟩
    let j : Fin (middle n) := ⟨k - 1, by omega⟩
    let p : Tri (middle n) := ⟨(i,j), by change h - 1 ≤ k - 1; omega⟩
    refine ⟨p, Finset.mem_univ _, ?_⟩
    have h₁ : i.val + 1 = h := by dsimp [i]; omega
    have h₂ : j.val + 1 = k := by dsimp [j]; omega
    change (⟨i.val + 1, j.val + 1⟩ : Σ _ : ℕ, ℕ) = ⟨h,k⟩
    rw [h₁, h₂]
  · intro p _
    exact eigenvalue_factor n p

end
end SandpileProof

open SandpileProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a348567.main := by
  intro n
  calc
    (a n : ℝ) = (↑(LinearMap.det (foldLap (R := ℤ) n)) : ℝ) := by
      have hd : 0 < (↑(LinearMap.det (foldLap (R := ℤ) n)) : ℝ) := by
        rw [determinant_cast, det_eigenvalues]
        exact Finset.prod_pos fun p _ => eigenvalue_pos n p
      have hi : 0 ≤ LinearMap.det (foldLap (R := ℤ) n) := by
        exact_mod_cast hd.le
      have he : (((LinearMap.det (foldLap (R := ℤ) n)).natAbs : ℕ) : ℤ) =
          LinearMap.det (foldLap (R := ℤ) n) := by
        rw [Int.natCast_natAbs, abs_of_nonneg hi]
      rw [count_det]
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) he
    _ = ∏ p, eigenvalue n p := (determinant_cast n).trans (det_eigenvalues n)
    _ = _ := prod_eigenvalue n
