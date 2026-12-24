import OMAStatements.S_mo_336749
import Mathlib
-- Credit: @pankajarm
-- Homotopy transfer: F_n = -h(Phi_F), b_V,n = p(Phi_F); key identity from the W-Jacobi summed over partitions.

open OMA.S_mo_336749

namespace X291H

variable {K W V : Type} [CommRing K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {GW : Grading K W} {GV : Grading K V}

theorem allHomog_iff {M : Type} [AddCommGroup M] [Module K M] (G : Grading K M) :
    ∀ xs : List (Int × M), AllHomog G xs ↔ ∀ x ∈ xs, G.isHomog x.1 x.2
  | [] => by simp [AllHomog]
  | (d, x) :: rest => by simp [AllHomog, allHomog_iff G rest]

theorem listDeg_eq {α : Type} : ∀ xs : List (Int × α), listDeg xs = (xs.map Prod.fst).sum
  | [] => rfl
  | (d, x) :: rest => by simp [listDeg, listDeg_eq rest]

theorem listDeg_perm {α : Type} {xs ys : List (Int × α)} (h : xs.Perm ys) :
    listDeg xs = listDeg ys := by
  rw [listDeg_eq, listDeg_eq]; exact (h.map _).sum_eq

theorem listDeg_append {α : Type} (xs ys : List (Int × α)) :
    listDeg (xs ++ ys) = listDeg xs + listDeg ys := by
  simp [listDeg_eq]

theorem listDeg_blocks {α β : Type} (G : List (Int × α) → β) :
    ∀ bs : List (List (Int × α)),
      listDeg (bs.map fun blk => (listDeg blk, G blk)) = listDeg bs.flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons, listDeg_append]
    rw [← listDeg_blocks G bs]; rfl

theorem insert_struct {α : Type} (d : Int) (x : α) :
    ∀ bs : List (List (Int × α)), ∀ q ∈ insertIntoBlocks d x bs,
      q.2.flatten.Perm ((d, x) :: bs.flatten) ∧
      ((∀ b ∈ bs, b ≠ []) → ∀ b ∈ q.2, b ≠ [])
  | [] => by simp [insertIntoBlocks]
  | b :: bs => by
    intro q hq
    simp only [insertIntoBlocks, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨e, rest⟩, hmem, rfl⟩
    · refine ⟨by simp, ?_⟩
      intro hne c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp
      · exact hne c (by simp [hc])
    · obtain ⟨h1, h2⟩ := insert_struct d x bs (e, rest) hmem
      refine ⟨?_, ?_⟩
      · simp only [List.flatten_cons]
        exact ((List.Perm.append_left b h1).trans (List.perm_middle))
      · intro hne c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hne _ (by simp)
        · exact h2 (fun c hc => hne c (by simp [hc])) c hc

theorem part_struct {α : Type} :
    ∀ xs : List (Int × α), ∀ q ∈ partitions xs,
      q.2.flatten.Perm xs ∧ ∀ b ∈ q.2, b ≠ []
  | [] => by simp [partitions]
  | (d, x) :: rest => by
    intro q hq
    simp only [partitions, List.mem_flatMap, List.mem_cons, List.mem_map] at hq
    obtain ⟨⟨e, bs⟩, hmem, hq⟩ := hq
    obtain ⟨h1, h2⟩ := part_struct rest (e, bs) hmem
    rcases hq with rfl | ⟨⟨e', bs'⟩, hmem', rfl⟩
    · refine ⟨by simpa using h1, ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp
      · exact h2 b hb
    · obtain ⟨g1, g2⟩ := insert_struct d x bs (e', bs') hmem'
      exact ⟨g1.trans (h1.cons _), g2 h2⟩

theorem block_lt {α : Type} {xs : List (Int × α)} {q : Int × List (List (Int × α))}
    (hq : q ∈ partitions xs) (h2 : 2 ≤ q.2.length) {blk : List (Int × α)} (hb : blk ∈ q.2) :
    blk.length < xs.length := by
  obtain ⟨h1, hne⟩ := part_struct xs q hq
  rw [← h1.length_eq]
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hb
  rw [hl] at h2 hne ⊢
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  rcases l1 with _ | ⟨c, l1⟩
  · rcases l2 with _ | ⟨c, l2⟩
    · simp at h2
    · have : c ≠ [] := hne c (by simp)
      have : 0 < c.length := List.length_pos_iff.mpr this
      simp; omega
  · have : c ≠ [] := hne c (by simp)
    have : 0 < c.length := List.length_pos_iff.mpr this
    simp; omega

theorem block_sub {α : Type} {xs : List (Int × α)} {q : Int × List (List (Int × α))}
    (hq : q ∈ partitions xs) {blk : List (Int × α)} (hb : blk ∈ q.2) :
    ∀ y ∈ blk, y ∈ xs := by
  intro y hy
  obtain ⟨h1, _⟩ := part_struct xs q hq
  exact h1.subset (List.mem_flatten.mpr ⟨blk, hb, hy⟩)

/-- The sum over partitions with at least two blocks. -/
def phiS (LW : LInfAlg K W GW) (G : List (Int × V) → W) (xs : List (Int × V)) : W :=
  listSum ((partitions xs).map fun q =>
    if 2 ≤ q.2.length then sgn K q.1 • LW.b (q.2.map fun blk => (listDeg blk, G blk)) else 0)

theorem phiS_congr (LW : LInfAlg K W GW) (G1 G2 : List (Int × V) → W) (xs : List (Int × V))
    (hG : ∀ blk : List (Int × V), blk.length < xs.length → (∀ y ∈ blk, y ∈ xs) →
      G1 blk = G2 blk) :
    phiS LW G1 xs = phiS LW G2 xs := by
  unfold phiS
  congr 1
  apply List.map_congr_left
  intro q hq
  split_ifs with h2
  · congr 2
    apply List.map_congr_left
    intro blk hb
    rw [hG blk (block_lt hq h2 hb) (block_sub hq hb)]
  · rfl

def fF (LW : LInfAlg K W GW) (i : V → W) (h : W → W) : ℕ → List (Int × V) → W
  | 0, _ => 0
  | n + 1, xs => if 2 ≤ xs.length then -h (phiS LW (fF LW i h n) xs)
      else listSum (xs.map fun x => i x.2)

theorem fF_stable (LW : LInfAlg K W GW) (i : V → W) (h : W → W) :
    ∀ n m : ℕ, ∀ xs : List (Int × V), xs.length ≤ n → xs.length ≤ m →
      fF LW i h n xs = fF LW i h m xs := by
  intro n
  induction n with
  | zero =>
    intro m xs h1 h2
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases m <;> simp [fF, listSum]
  | succ n ih =>
    intro m xs h1 h2
    rcases m with _ | m
    · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [fF, listSum]
    · simp only [fF]
      split_ifs with h3
      · congr 2
        apply phiS_congr
        intro blk hb _
        exact ih m blk (by omega) (by omega)
      · rfl

def Fm (LW : LInfAlg K W GW) (i : V → W) (h : W → W) (xs : List (Int × V)) : W :=
  fF LW i h xs.length xs

theorem Fm_ge2 (LW : LInfAlg K W GW) (i : V → W) (h : W → W) (xs : List (Int × V))
    (hx : 2 ≤ xs.length) : Fm LW i h xs = -h (phiS LW (Fm LW i h) xs) := by
  unfold Fm
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by omega⟩
  rw [hn]; simp only [fF, if_pos (show 2 ≤ xs.length from hx)]
  congr 2
  apply phiS_congr
  intro blk hb _
  exact fF_stable LW i h n blk.length blk (by omega) le_rfl

theorem Fm_nil (LW : LInfAlg K W GW) (i : V → W) (h : W → W) : Fm LW i h [] = 0 := rfl

theorem Fm_one (LW : LInfAlg K W GW) (i : V → W) (h : W → W) (d : Int) (v : V) :
    Fm LW i h [(d, v)] = i v := by
  simp [Fm, fF, listSum]


theorem listSum_homog {M : Type} [AddCommGroup M] [Module K M] (G : Grading K M) (d : Int) :
    ∀ l : List M, (∀ x ∈ l, G.isHomog d x) → G.isHomog d (listSum l)
  | [] => fun _ => G.homog_zero d
  | x :: l => fun h => G.homog_add d _ _ (h x (by simp))
      (listSum_homog G d l (fun y hy => h y (by simp [hy])))

theorem phiS_homog (LW : LInfAlg K W GW) (G : List (Int × V) → W) (xs : List (Int × V))
    (hxs : AllHomog GV xs)
    (hG : ∀ blk : List (Int × V), blk ≠ [] → blk.length < xs.length → (∀ y ∈ blk, y ∈ xs) →
      GW.isHomog (listDeg blk) (G blk)) :
    GW.isHomog (listDeg xs + 1) (phiS LW G xs) := by
  unfold phiS
  apply listSum_homog
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  split_ifs with h2
  · apply GW.homog_smul
    have hd : listDeg (q.2.map fun blk => (listDeg blk, G blk)) = listDeg xs := by
      rw [listDeg_blocks]; exact listDeg_perm (part_struct xs q hq).1
    rw [← hd]
    apply LW.b_homog
    · rw [allHomog_iff]
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨blk, hb, rfl⟩ := hy
      exact hG blk ((part_struct xs q hq).2 blk hb) (block_lt hq h2 hb) (block_sub hq hb)
    · intro hnil
      have : q.2 = [] := List.map_eq_nil_iff.mp hnil
      rw [this] at h2; simp at h2
  · exact GW.homog_zero _

theorem allHomog_sub {M : Type} [AddCommGroup M] [Module K M] (G : Grading K M)
    {xs ys : List (Int × M)} (h : AllHomog G xs) (hs : ∀ y ∈ ys, y ∈ xs) : AllHomog G ys := by
  rw [allHomog_iff] at h ⊢
  exact fun y hy => h y (hs y hy)

theorem Fm_homog (LW : LInfAlg K W GW) (i : V → W) (h : W → W)
    (hi : ∀ d x, GV.isHomog d x → GW.isHomog d (i x))
    (hh : ∀ d x, GW.isHomog d x → GW.isHomog (d - 1) (h x)) :
    ∀ n : ℕ, ∀ xs : List (Int × V), xs.length ≤ n → AllHomog GV xs → xs ≠ [] →
      GW.isHomog (listDeg xs) (Fm LW i h xs) := by
  intro n
  induction n with
  | zero => intro xs hl _ hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro xs hl hxs hne
    by_cases h2 : 2 ≤ xs.length
    · rw [Fm_ge2 LW i h xs h2]
      apply GW.homog_neg
      have := hh _ _ (phiS_homog LW (Fm LW i h) xs hxs (fun blk hb hlt hsub =>
        ih blk (by omega) (allHomog_sub GV hxs hsub) hb))
      simpa using this
    · obtain ⟨⟨d, v⟩, rfl⟩ : ∃ x, xs = [x] := by
        rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
        · exact absurd rfl hne
        · exact ⟨x, rfl⟩
        · simp at h2
      rw [Fm_one]; simpa [listDeg] using hi d v hxs.1

/-- Transferred brackets on V. -/
def bV (LW : LInfAlg K W GW) (i : V → W) (p : W → V) (h : W → W) (dd : V → V)
    (xs : List (Int × V)) : V :=
  if 2 ≤ xs.length then p (phiS LW (Fm LW i h) xs) else listSum (xs.map fun x => dd x.2)

theorem sgn_mul_self (e : Int) : sgn K e * sgn K e = 1 := by
  unfold sgn; split_ifs <;> simp

theorem omega_zero_left (K W : Type) [CommRing K] [AddCommGroup W] [Module K W]
    {GW : Grading K W} (LW : LInfAlg K W GW) (om : W → W → K)
    (hc : IsCyclicLInfAlg K W GW LW om) (y : W) : om 0 y = 0 := by
  have := hc.add_left 0 0 y
  simp at this; exact this


theorem h_neg {CW : CyclicLInfAlg K W GW} {dV : CochainDiff K V GV}
    (sdr : CyclicSDR K W V CW dV) (x : W) : sdr.h (-x) = -sdr.h x := by
  have := sdr.h_add x (-x)
  simp at this
  have h0 : sdr.h 0 = 0 := by simpa using sdr.h_smul 0 0
  rw [h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem om_neg_left {CW : CyclicLInfAlg K W GW} (x y : W) :
    CW.omega (-x) y = -CW.omega x y := by
  have := CW.isCyclic.add_left x (-x) y
  rw [add_neg_cancel, omega_zero_left K W CW.alg CW.omega CW.isCyclic] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem h_Fm {CW : CyclicLInfAlg K W GW} {dV : CochainDiff K V GV}
    (sdr : CyclicSDR K W V CW dV) (ys : List (Int × V)) (hne : ys ≠ []) :
    sdr.h (Fm CW.alg sdr.i sdr.h ys) = 0 := by
  by_cases h2 : 2 ≤ ys.length
  · rw [Fm_ge2 _ _ _ ys h2, h_neg, sdr.h_sq, neg_zero]
  · obtain ⟨⟨d, v⟩, rfl⟩ : ∃ x, ys = [x] := by
      rcases ys with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact absurd rfl hne
      · exact ⟨x, rfl⟩
      · simp at h2
    rw [Fm_one, sdr.h_i]

theorem cyc_morph_aux {CW : CyclicLInfAlg K W GW} {dV : CochainDiff K V GV}
    (sdr : CyclicSDR K W V CW dV) (xs ys : List (Int × V)) (hx : AllHomog GV xs)
    (hy : AllHomog GV ys) (hyne : ys ≠ []) (h2 : 2 ≤ xs.length) :
    CW.omega (Fm CW.alg sdr.i sdr.h xs) (Fm CW.alg sdr.i sdr.h ys) = 0 := by
  rw [Fm_ge2 _ _ _ xs h2, om_neg_left]
  have hph := phiS_homog CW.alg (Fm CW.alg sdr.i sdr.h) xs hx (fun blk hb hlt hsub =>
    Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog blk.length blk le_rfl
      (allHomog_sub GV hx hsub) hb)
  have hFy := Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog ys.length ys le_rfl hy hyne
  rw [sdr.h_cyclic _ _ _ _ hph hFy, h_Fm sdr ys hyne]
  have := CW.isCyclic.smul_right 0 (phiS CW.alg (Fm CW.alg sdr.i sdr.h) xs) 0
  simp at this
  simp [this]

theorem cyc_morph {CW : CyclicLInfAlg K W GW} {dV : CochainDiff K V GV}
    (sdr : CyclicSDR K W V CW dV) (xs ys : List (Int × V)) (hx : AllHomog GV xs)
    (hy : AllHomog GV ys) (hxne : xs ≠ []) (hyne : ys ≠ []) (hl : xs.length + ys.length ≥ 3) :
    CW.omega (Fm CW.alg sdr.i sdr.h xs) (Fm CW.alg sdr.i sdr.h ys) = 0 := by
  by_cases h2 : 2 ≤ xs.length
  · exact cyc_morph_aux sdr xs ys hx hy hyne h2
  · have hFx := Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog xs.length xs le_rfl hx hxne
    have hFy := Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog ys.length ys le_rfl hy hyne
    rw [CW.isCyclic.antisymm _ _ _ _ hFy hFx, cyc_morph_aux sdr ys xs hy hx hxne (by omega)]
    simp


theorem listDeg_map {α β : Type} (g : α → β) :
    ∀ xs : List (Int × α), listDeg (xs.map fun q => (q.1, g q.2)) = listDeg xs
  | [] => rfl
  | (d, x) :: rest => by simp [listDeg, listDeg_map g rest]

theorem insert_map {α β : Type} (g : α → β) (d : Int) (x : α) :
    ∀ bs : List (List (Int × α)),
      insertIntoBlocks d (g x) (bs.map (List.map fun q => (q.1, g q.2))) =
        (insertIntoBlocks d x bs).map (fun q => (q.1, q.2.map (List.map fun r => (r.1, g r.2))))
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, insertIntoBlocks, insert_map g d x bs, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [listDeg_map]

theorem part_map {α β : Type} (g : α → β) :
    ∀ xs : List (Int × α),
      partitions (xs.map fun q => (q.1, g q.2)) =
        (partitions xs).map (fun q => (q.1, q.2.map (List.map fun r => (r.1, g r.2))))
  | [] => rfl
  | (d, x) :: rest => by
    simp only [List.map_cons, partitions, part_map g rest, List.flatMap_map, List.map_flatMap]
    congr 1
    funext q
    simp [insert_map, List.map_map, Function.comp_def]

def sub (z : V) (t : List (Int × Option V)) : List (Int × V) :=
  t.map fun q => (q.1, q.2.getD z)

def nn (r : Int × Option V) : Bool := r.2.isNone

theorem listSum_lin {α : Type} (c : K) (f g : α → W) :
    ∀ l : List α, listSum (l.map fun q => c • f q + g q) =
      c • listSum (l.map f) + listSum (l.map g)
  | [] => by simp [listSum]
  | a :: l => by
    simp only [List.map_cons, listSum, listSum_lin c f g l, smul_add]; abel

theorem b_lin (LW : LInfAlg K W GW) (A : List (Int × W)) (e : Int) (c : K) (u v : W)
    (B : List (Int × W)) (hA : AllHomog GW A) (hu : GW.isHomog e u) (hv : GW.isHomog e v)
    (hB : AllHomog GW B) :
    LW.b (A ++ (e, c • u + v) :: B) = c • LW.b (A ++ (e, u) :: B) + LW.b (A ++ (e, v) :: B) := by
  rw [LW.b_add A e (c • u) v B hA (GW.homog_smul e c u hu) hv hB, LW.b_smul A e c u B hA hu hB]

theorem one_split :
    ∀ bs : List (List (Int × Option V)), (bs.map (List.countP nn)).sum = 1 →
      ∃ L1 b L2, bs = L1 ++ b :: L2 ∧ b.countP nn = 1 ∧ ∀ c ∈ L1 ++ L2, c.countP nn = 0
  | [] => by simp
  | b :: rest => by
    intro h
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hb : b.countP nn = 1
    · refine ⟨[], b, rest, rfl, hb, ?_⟩
      have : (rest.map (List.countP nn)).sum = 0 := by omega
      rw [List.sum_eq_zero_iff] at this
      intro c hc
      exact this _ (List.mem_map.mpr ⟨c, by simpa using hc, rfl⟩)
    · have h0 : b.countP nn = 0 := by omega
      obtain ⟨L1, b', L2, rfl, h1, h2⟩ := one_split rest (by omega)
      refine ⟨b :: L1, b', L2, rfl, h1, ?_⟩
      intro c hc
      simp only [List.cons_append, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h0
      · exact h2 c hc

theorem sub_const (z z' : V) (t : List (Int × Option V)) (h : t.countP nn = 0) :
    sub z t = sub z' t := by
  unfold sub
  apply List.map_congr_left
  intro r hr
  rw [List.countP_eq_zero] at h
  have := h r hr
  simp only [nn, Option.isNone_iff_eq_none] at this
  obtain ⟨a, b⟩ := r
  cases b with
  | none => exact absurd rfl this
  | some v => rfl

theorem sub_homog (c : K) (x y : V) (t : List (Int × Option V))
    (hx : AllHomog GV (sub x t)) (hy : AllHomog GV (sub y t)) :
    AllHomog GV (sub (c • x + y) t) := by
  rw [allHomog_iff] at hx hy ⊢
  intro r hr
  simp only [sub, List.mem_map] at hr hx hy
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := hr
  have h1 := hx _ ⟨(a, b), hm, rfl⟩
  have h2 := hy _ ⟨(a, b), hm, rfl⟩
  cases b with
  | none => exact GV.homog_add _ _ _ (GV.homog_smul _ _ _ h1) h2
  | some v => exact h1

theorem sub_mem {z : V} {t blk : List (Int × Option V)} (hs : ∀ r ∈ blk, r ∈ t) :
    ∀ r ∈ sub z blk, r ∈ sub z t := by
  intro r hr
  simp only [sub, List.mem_map] at hr ⊢
  obtain ⟨a, ha, rfl⟩ := hr
  exact ⟨a, hs a ha, rfl⟩

theorem countP_flatten_part {t : List (Int × Option V)} {q} (hq : q ∈ partitions t) :
    (q.2.map (List.countP nn)).sum = t.countP nn := by
  rw [← (part_struct t q hq).1.countP_eq, List.countP_flatten]

theorem part_sub (z : V) (t : List (Int × Option V)) :
    partitions (sub z t) = (partitions t).map (fun q => (q.1, q.2.map (sub z))) :=
  part_map (fun o => Option.getD o z) t

theorem phiS_lin (LW : LInfAlg K W GW) (G : List (Int × V) → W) (c : K) (x y : V)
    (t : List (Int × Option V)) (hc : t.countP nn = 1)
    (hx : AllHomog GV (sub x t)) (hy : AllHomog GV (sub y t))
    (hG : ∀ blk : List (Int × Option V), blk.length < t.length → blk.countP nn = 1 →
      AllHomog GV (sub x blk) → AllHomog GV (sub y blk) →
      G (sub (c • x + y) blk) = c • G (sub x blk) + G (sub y blk))
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk →
      GW.isHomog (listDeg blk) (G blk)) :
    phiS LW G (sub (c • x + y) t) = c • phiS LW G (sub x t) + phiS LW G (sub y t) := by
  unfold phiS
  simp only [part_sub, List.map_map]
  rw [← listSum_lin]
  congr 1
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply, List.length_map]
  split_ifs with h2
  · rw [smul_comm c (sgn K q.1), ← smul_add]
    congr 1
    obtain ⟨L1, b, L2, hsplit, hb1, hb0⟩ := one_split q.2 (by rw [countP_flatten_part hq, hc])
    have hbne : b ≠ [] := (part_struct t q hq).2 b (by rw [hsplit]; simp)
    have hbl : b.length < t.length := block_lt hq h2 (by rw [hsplit]; simp)
    have hrest : ∀ c ∈ L1 ++ L2, ∀ z z' : V, sub z c = sub z' c :=
      fun c hc z z' => sub_const z z' c (hb0 c hc)
    have hAll : ∀ (z : V), AllHomog GV (sub z t) → ∀ blk ∈ q.2, AllHomog GV (sub z blk) :=
      fun z hz blk hblk => allHomog_sub GV hz (sub_mem (block_sub hq hblk))
    have hxb := hAll x hx b (by rw [hsplit]; simp)
    have hyb := hAll y hy b (by rw [hsplit]; simp)
    have hsubne : ∀ z : V, ∀ blk ∈ q.2, sub z blk ≠ [] := fun z blk hm => by
      simp [sub]; exact (part_struct t q hq).2 blk hm
    have hHb : ∀ blk ∈ q.2, GW.isHomog (listDeg (sub x blk)) (G (sub x blk)) :=
      fun blk hm => hGh _ (hsubne x blk hm) (hAll x hx blk hm)
    rw [hsplit] at hsubne hHb
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
    have e1 : ∀ z : V, L1.map (fun blk => (listDeg (sub z blk), G (sub z blk))) =
        L1.map (fun blk => (listDeg (sub x blk), G (sub x blk))) := by
      intro z; apply List.map_congr_left; intro blk hblk
      rw [hrest blk (by simp [hblk]) z x]
    have e2 : ∀ z : V, L2.map (fun blk => (listDeg (sub z blk), G (sub z blk))) =
        L2.map (fun blk => (listDeg (sub x blk), G (sub x blk))) := by
      intro z; apply List.map_congr_left; intro blk hblk
      rw [hrest blk (by simp [hblk]) z x]
    rw [e1 (c • x + y), e1 y, e2 (c • x + y), e2 y]
    have hd : ∀ z z' : V, listDeg (sub z b) = listDeg (sub z' b) := fun z z' => by
      simp only [sub]
      rw [listDeg_map (fun o => Option.getD o z) b, listDeg_map (fun o => Option.getD o z') b]
    rw [hd (c • x + y) x, hd y x, hG b hbl hb1 hxb hyb]
    apply b_lin
    · rw [allHomog_iff]; intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨blk, hblk, rfl⟩ := hr
      exact hHb blk (by simp [hblk])
    · exact hHb b (by simp)
    · rw [hd x y]; exact hGh _ (hsubne y b (by simp)) hyb
    · rw [allHomog_iff]; intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨blk, hblk, rfl⟩ := hr
      exact hHb blk (by simp [hblk])
  · simp


theorem sgn_add (a b : Int) : sgn K (a + b) = sgn K a * sgn K b := by
  unfold sgn
  split_ifs <;> (try simp) <;> omega

theorem sgn_pm (a : Int) : sgn K a = 1 ∨ sgn K a = -1 := by
  unfold sgn; split_ifs <;> simp

theorem listSum_append (a b : List W) : listSum (a ++ b) = listSum a + listSum b := by
  induction a with
  | nil => simp [listSum]
  | cons x a ih => simp only [List.cons_append, listSum, ih]; abel

theorem listSum_flatMap {α : Type} (f : α → List W) :
    ∀ l : List α, listSum (l.flatMap f) = listSum (l.map fun a => listSum (f a))
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_cons, listSum, listSum_append, listSum_flatMap f l]

theorem listSum_smul {α : Type} (c : K) (f : α → W) :
    ∀ l : List α, listSum (l.map fun q => c • f q) = c • listSum (l.map f)
  | [] => by simp [listSum]
  | a :: l => by simp only [List.map_cons, listSum, listSum_smul c f l, smul_add]

/-- Insertion operator. -/
def Ins (d : Int) (a : V) (Ψ : List (List (Int × V)) → W) (bs : List (List (Int × V))) : W :=
  listSum ((insertIntoBlocks d a bs).map fun q => sgn K q.1 • Ψ q.2)

def Ext (d : Int) (a : V) (Ψ : List (List (Int × V)) → W) (bs : List (List (Int × V))) : W :=
  Ψ ([(d, a)] :: bs) + Ins (K := K) d a Ψ bs

def SS (Ψ : List (List (Int × V)) → W) (xs : List (Int × V)) : W :=
  listSum ((partitions xs).map fun q => sgn K q.1 • Ψ q.2)

theorem sgn_zero : sgn K 0 = 1 := by simp [sgn]

theorem Ins_nil (d : Int) (a : V) (Ψ : List (List (Int × V)) → W) :
    Ins (K := K) d a Ψ [] = 0 := rfl

theorem Ins_cons (d : Int) (a : V) (Ψ : List (List (Int × V)) → W) (b : List (Int × V))
    (bs : List (List (Int × V))) :
    Ins (K := K) d a Ψ (b :: bs) = Ψ (((d, a) :: b) :: bs) +
      sgn K (d * listDeg b) • Ins (K := K) d a (fun bs' => Ψ (b :: bs')) bs := by
  unfold Ins
  simp only [insertIntoBlocks, List.map_cons, listSum, List.map_map, sgn_zero, one_smul]
  congr 1
  rw [← listSum_smul]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [sgn_add, mul_smul, Function.comp_apply]
  exact smul_comm _ _ _

theorem Ins_smul (d : Int) (a : V) (c : K) (Ψ : List (List (Int × V)) → W)
    (bs : List (List (Int × V))) :
    Ins (K := K) d a (fun bs => c • Ψ bs) bs = c • Ins (K := K) d a Ψ bs := by
  unfold Ins
  rw [← listSum_smul]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]; rw [smul_comm]

theorem Ins_add (d : Int) (a : V) (Ψ1 Ψ2 : List (List (Int × V)) → W)
    (bs : List (List (Int × V))) :
    Ins (K := K) d a (fun bs => Ψ1 bs + Ψ2 bs) bs =
      Ins (K := K) d a Ψ1 bs + Ins (K := K) d a Ψ2 bs := by
  have := listSum_lin (W := W) (1 : K) (fun q : Int × List (List (Int × V)) => sgn K q.1 • Ψ1 q.2)
    (fun q => sgn K q.1 • Ψ2 q.2) (insertIntoBlocks d a bs)
  simp only [one_smul] at this
  unfold Ins
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro q _
  simp [smul_add]

theorem SS_cons (Ψ : List (List (Int × V)) → W) (d : Int) (a : V) (rest : List (Int × V)) :
    SS (K := K) Ψ ((d, a) :: rest) = SS (K := K) (Ext (K := K) d a Ψ) rest := by
  unfold SS
  simp only [partitions, List.map_flatMap, listSum_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [List.map_cons, listSum, List.map_map, Ext, smul_add]
  congr 1
  unfold Ins
  rw [← listSum_smul]
  congr 1
  apply List.map_congr_left
  intro r _
  simp [sgn_add, mul_smul]

theorem SS_smul (Ψ : List (List (Int × V)) → W) (c : K) (xs : List (Int × V)) :
    SS (K := K) (fun bs => c • Ψ bs) xs = c • SS (K := K) Ψ xs := by
  unfold SS
  rw [← listSum_smul]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]; rw [smul_comm]

/-- Graded symmetry properties of a function on block lists. -/
def SymP (Ψ : List (List (Int × V)) → W) : Prop :=
  (∀ B b1 b2 C, Ψ (B ++ b2 :: b1 :: C) = sgn K (listDeg b1 * listDeg b2) • Ψ (B ++ b1 :: b2 :: C)) ∧
  (∀ B P dx x dy y Q C, Ψ (B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C) =
      sgn K (dx * dy) • Ψ (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C))

theorem SymP_shift {Ψ : List (List (Int × V)) → W} (h : SymP (K := K) Ψ) (b : List (Int × V)) :
    SymP (K := K) (fun bs => Ψ (b :: bs)) :=
  ⟨fun B b1 b2 C => h.1 (b :: B) b1 b2 C, fun B P dx x dy y Q C => h.2 (b :: B) P dx x dy y Q C⟩

theorem SymP_add {Ψ1 Ψ2 : List (List (Int × V)) → W} (h1 : SymP (K := K) Ψ1)
    (h2 : SymP (K := K) Ψ2) : SymP (K := K) (fun bs => Ψ1 bs + Ψ2 bs) :=
  ⟨fun B b1 b2 C => by simp only [h1.1 B b1 b2 C, h2.1 B b1 b2 C, smul_add],
   fun B P dx x dy y Q C => by simp only [h1.2 B P dx x dy y Q C, h2.2 B P dx x dy y Q C, smul_add]⟩

theorem listDeg_cons {α : Type} (d : Int) (x : α) (l : List (Int × α)) :
    listDeg ((d, x) :: l) = d + listDeg l := rfl

theorem Ins_sym1 (d : Int) (a : V) : ∀ (B : List (List (Int × V))) (Ψ : List (List (Int × V)) → W),
    SymP (K := K) Ψ → ∀ b1 b2 C,
    Ins (K := K) d a Ψ (B ++ b2 :: b1 :: C) =
      sgn K (listDeg b1 * listDeg b2) • Ins (K := K) d a Ψ (B ++ b1 :: b2 :: C)
  | [], Ψ, h, b1, b2, C => by
    simp only [List.nil_append, Ins_cons]
    have e1 : (fun bs' => Ψ (b2 :: b1 :: bs')) =
        fun bs' => sgn K (listDeg b1 * listDeg b2) • Ψ (b1 :: b2 :: bs') :=
      funext fun bs' => h.1 [] b1 b2 bs'
    rw [e1, Ins_smul]
    have e2 := h.1 [] b1 ((d, a) :: b2) C
    have e3 := h.1 [] ((d, a) :: b1) b2 C
    simp only [List.nil_append] at e2 e3
    rw [e2, e3]
    simp only [listDeg_cons, smul_add, smul_smul]
    rcases sgn_pm (K := K) (listDeg b1 * listDeg b2) with hs | hs <;>
    rcases sgn_pm (K := K) (d * listDeg b1) with ht | ht <;>
    rcases sgn_pm (K := K) (d * listDeg b2) with hu | hu <;>
    simp only [mul_add, add_mul, sgn_add, mul_comm (listDeg b2) (listDeg b1),
      mul_comm (listDeg b1) d, mul_comm (listDeg b2) d, hs, ht, hu] <;> module
  | b :: B, Ψ, h, b1, b2, C => by
    simp only [List.cons_append, Ins_cons]
    have e1 := h.1 (((d, a) :: b) :: B) b1 b2 C
    simp only [List.cons_append] at e1
    rw [e1, Ins_sym1 d a B (fun bs' => Ψ (b :: bs')) (SymP_shift h b) b1 b2 C]
    rw [smul_add, smul_comm]

theorem perm_swap_mid {α : Type} (P Q : List α) (x y : α) :
    (P ++ y :: x :: Q).Perm (P ++ x :: y :: Q) :=
  List.Perm.append_left P (List.Perm.swap x y Q)

theorem Ins_sym2 (d : Int) (a : V) : ∀ (B : List (List (Int × V))) (Ψ : List (List (Int × V)) → W),
    SymP (K := K) Ψ → ∀ P dx x dy y Q C,
    Ins (K := K) d a Ψ (B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C) =
      sgn K (dx * dy) • Ins (K := K) d a Ψ (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C)
  | [], Ψ, h, P, dx, x, dy, y, Q, C => by
    simp only [List.nil_append, Ins_cons]
    have e1 : (fun bs' => Ψ ((P ++ (dy, y) :: (dx, x) :: Q) :: bs')) =
        fun bs' => sgn K (dx * dy) • Ψ ((P ++ (dx, x) :: (dy, y) :: Q) :: bs') :=
      funext fun bs' => h.2 [] P dx x dy y Q bs'
    rw [e1, Ins_smul]
    have e2 := h.2 [] ((d, a) :: P) dx x dy y Q C
    simp only [List.nil_append, List.cons_append] at e2
    rw [e2, listDeg_perm (perm_swap_mid P Q (dx, x) (dy, y))]
    rw [smul_add, smul_comm]
  | b :: B, Ψ, h, P, dx, x, dy, y, Q, C => by
    simp only [List.cons_append, Ins_cons]
    have e1 := h.2 (((d, a) :: b) :: B) P dx x dy y Q C
    simp only [List.cons_append] at e1
    rw [e1, Ins_sym2 d a B (fun bs' => Ψ (b :: bs')) (SymP_shift h b) P dx x dy y Q C]
    rw [smul_add, smul_comm]

theorem SymP_Ext {Ψ : List (List (Int × V)) → W} (h : SymP (K := K) Ψ) (d : Int) (a : V) :
    SymP (K := K) (Ext (K := K) d a Ψ) := by
  have hA : SymP (K := K) (fun bs => Ψ ([(d, a)] :: bs)) := SymP_shift h _
  have hI : SymP (K := K) (Ins (K := K) d a Ψ) :=
    ⟨fun B b1 b2 C => Ins_sym1 d a B Ψ h b1 b2 C,
     fun B P dx x dy y Q C => Ins_sym2 d a B Ψ h P dx x dy y Q C⟩
  exact SymP_add hA hI


theorem InsIns (dx : Int) (x : V) (dy : Int) (y : V) :
    ∀ (bs : List (List (Int × V))) (Ψ : List (List (Int × V)) → W), SymP (K := K) Ψ →
    Ins (K := K) dx x (Ins (K := K) dy y Ψ) bs =
      sgn K (dx * dy) • Ins (K := K) dy y (Ins (K := K) dx x Ψ) bs
  | [], Ψ, h => by simp [Ins_nil]
  | b :: bs, Ψ, h => by
    rw [Ins_cons dx x (Ins (K := K) dy y Ψ) b bs, Ins_cons dy y (Ins (K := K) dx x Ψ) b bs]
    have f1 : (fun bs' => Ins (K := K) dy y Ψ (b :: bs')) = fun bs' =>
        Ψ (((dy, y) :: b) :: bs') + sgn K (dy * listDeg b) •
          Ins (K := K) dy y (fun bs'' => Ψ (b :: bs'')) bs' :=
      funext fun bs' => Ins_cons dy y Ψ b bs'
    have f2 : (fun bs' => Ins (K := K) dx x Ψ (b :: bs')) = fun bs' =>
        Ψ (((dx, x) :: b) :: bs') + sgn K (dx * listDeg b) •
          Ins (K := K) dx x (fun bs'' => Ψ (b :: bs'')) bs' :=
      funext fun bs' => Ins_cons dx x Ψ b bs'
    rw [f1, f2, Ins_add, Ins_add, Ins_smul, Ins_smul,
      InsIns dx x dy y bs (fun bs'' => Ψ (b :: bs'')) (SymP_shift h b)]
    rw [Ins_cons dy y Ψ ((dx, x) :: b) bs, Ins_cons dx x Ψ ((dy, y) :: b) bs]
    have e := h.2 [] [] dx x dy y b bs
    simp only [List.nil_append] at e
    rw [e]
    simp only [listDeg_cons, smul_add, smul_smul]
    rcases sgn_pm (K := K) (dx * dy) with hs | hs <;>
    rcases sgn_pm (K := K) (dx * listDeg b) with ht | ht <;>
    rcases sgn_pm (K := K) (dy * listDeg b) with hu | hu <;>
    simp only [mul_add, sgn_add, mul_comm dy dx, hs, ht, hu] <;> module

theorem ExtExt (dx : Int) (x : V) (dy : Int) (y : V) (Ψ : List (List (Int × V)) → W)
    (h : SymP (K := K) Ψ) (bs : List (List (Int × V))) :
    Ext (K := K) dx x (Ext (K := K) dy y Ψ) bs =
      sgn K (dx * dy) • Ext (K := K) dy y (Ext (K := K) dx x Ψ) bs := by
  unfold Ext
  rw [Ins_add, Ins_add, Ins_cons dy y Ψ [(dx, x)] bs, Ins_cons dx x Ψ [(dy, y)] bs]
  rw [InsIns dx x dy y bs Ψ h]
  have e1 := h.1 [] [(dx, x)] [(dy, y)] bs
  have e2 := h.2 [] [] dx x dy y [] bs
  simp only [List.nil_append] at e1 e2
  rw [e1, e2]
  simp only [listDeg_cons, listDeg, add_zero, smul_add, smul_smul]
  rcases sgn_pm (K := K) (dx * dy) with hs | hs <;>
  simp only [mul_comm dy dx, hs] <;> module

theorem SS_swap : ∀ (pre : List (Int × V)) (Ψ : List (List (Int × V)) → W), SymP (K := K) Ψ →
    ∀ dx x dy y post,
    SS (K := K) Ψ (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • SS (K := K) Ψ (pre ++ (dx, x) :: (dy, y) :: post)
  | [], Ψ, h, dx, x, dy, y, post => by
    simp only [List.nil_append, SS_cons]
    have : Ext (K := K) dx x (Ext (K := K) dy y Ψ) =
        fun bs => sgn K (dx * dy) • Ext (K := K) dy y (Ext (K := K) dx x Ψ) bs :=
      funext fun bs => ExtExt dx x dy y Ψ h bs
    rw [this, SS_smul]
  | (d, a) :: pre, Ψ, h, dx, x, dy, y, post => by
    simp only [List.cons_append, SS_cons]
    exact SS_swap pre (Ext (K := K) d a Ψ) (SymP_Ext h d a) dx x dy y post


theorem allHomog_perm {M : Type} [AddCommGroup M] [Module K M] (G : Grading K M)
    {xs ys : List (Int × M)} (h : xs.Perm ys) (hx : AllHomog G xs) : AllHomog G ys :=
  allHomog_sub G hx (fun y hy => h.symm.subset hy)

theorem blk_lt_flat {α : Type} {bs : List (List α)} (h2 : 2 ≤ bs.length)
    (hne : ∀ b ∈ bs, b ≠ []) {blk : List α} (hb : blk ∈ bs) :
    blk.length < bs.flatten.length := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hb
  rw [hl] at h2 hne ⊢
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  rcases l1 with _ | ⟨c, l1⟩
  · rcases l2 with _ | ⟨c, l2⟩
    · simp at h2
    · have : c ≠ [] := hne c (by simp)
      have : 0 < c.length := List.length_pos_iff.mpr this
      simp; omega
  · have : c ≠ [] := hne c (by simp)
    have : 0 < c.length := List.length_pos_iff.mpr this
    simp; omega

/-- Guard for the block-list function. -/
def Grd (GV : Grading K V) (n : ℕ) (bs : List (List (Int × V))) : Prop :=
  2 ≤ bs.length ∧ bs.flatten.length ≤ n ∧ (∀ b ∈ bs, b ≠ []) ∧ AllHomog GV bs.flatten

open Classical in
/-- Guarded block-list function. -/
noncomputable def PsiG (LW : LInfAlg K W GW) (GV : Grading K V) (G : List (Int × V) → W) (n : ℕ)
    (bs : List (List (Int × V))) : W :=
  if Grd GV n bs then LW.b (bs.map fun blk => (listDeg blk, G blk)) else 0

theorem Grd_perm {n : ℕ} {bs cs : List (List (Int × V))} (hl : bs.length = cs.length)
    (hp : bs.flatten.Perm cs.flatten) (hm : ∀ b ∈ cs, b ≠ [] → True)
    (hne : (∀ b ∈ bs, b ≠ []) ↔ (∀ b ∈ cs, b ≠ [])) :
    Grd GV n bs ↔ Grd GV n cs := by
  unfold Grd
  rw [hl, hp.length_eq, hne]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, allHomog_perm GV hp d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, allHomog_perm GV hp.symm d⟩

theorem Grd_blocks {n : ℕ} {bs : List (List (Int × V))} (h : Grd GV n bs) :
    ∀ blk ∈ bs, blk ≠ [] ∧ AllHomog GV blk ∧ blk.length < n := by
  intro blk hb
  obtain ⟨h2, hn, hne, hh⟩ := h
  refine ⟨hne blk hb, allHomog_sub GV hh (fun y hy => List.mem_flatten.mpr ⟨blk, hb, hy⟩), ?_⟩
  have := blk_lt_flat h2 hne hb
  omega

theorem mapped_homog (G : List (Int × V) → W) (L : List (List (Int × V)))
    (hG : ∀ blk ∈ L, GW.isHomog (listDeg blk) (G blk)) :
    AllHomog GW (L.map fun blk => (listDeg blk, G blk)) := by
  rw [allHomog_iff]
  intro r hr
  simp only [List.mem_map] at hr
  obtain ⟨blk, hb, rfl⟩ := hr
  exact hG blk hb

theorem PsiG_sym (LW : LInfAlg K W GW) (G : List (Int × V) → W) (n : ℕ)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hGs : ∀ P dx x dy y Q, (P ++ (dx, x) :: (dy, y) :: Q).length < n →
      AllHomog GV (P ++ (dx, x) :: (dy, y) :: Q) →
      G (P ++ (dy, y) :: (dx, x) :: Q) = sgn K (dx * dy) • G (P ++ (dx, x) :: (dy, y) :: Q)) :
    SymP (K := K) (PsiG LW GV G n) := by
  constructor
  · intro B b1 b2 C
    have hg : Grd GV n (B ++ b2 :: b1 :: C) ↔ Grd GV n (B ++ b1 :: b2 :: C) := by
      apply Grd_perm
      · simp
      · simp only [List.flatten_append, List.flatten_cons]
        exact List.Perm.append_left _ (by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm)
      · intros; trivial
      · simp only [List.mem_append, List.mem_cons]
        constructor
        · intro h b hb; apply h; tauto
        · intro h b hb; apply h; tauto
    unfold PsiG
    by_cases hG : Grd GV n (B ++ b1 :: b2 :: C)
    · rw [if_pos (hg.mpr hG), if_pos hG]
      have hb := Grd_blocks hG
      simp only [List.map_append, List.map_cons]
      have hmem : ∀ blk ∈ B ++ b1 :: b2 :: C, GW.isHomog (listDeg blk) (G blk) :=
        fun blk hm => hGh blk (hb blk hm).1 (hb blk hm).2.1
      apply LW.b_symm
      · exact mapped_homog G B (fun blk hm => hmem blk (by simp [hm]))
      · exact hmem b1 (by simp)
      · exact hmem b2 (by simp)
      · exact mapped_homog G C (fun blk hm => hmem blk (by simp [hm]))
    · rw [if_neg (fun h => hG (hg.mp h)), if_neg hG, smul_zero]
  · intro B P dx x dy y Q C
    have hp : (P ++ (dy, y) :: (dx, x) :: Q).Perm (P ++ (dx, x) :: (dy, y) :: Q) :=
      perm_swap_mid P Q _ _
    have hg : Grd GV n (B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C) ↔
        Grd GV n (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C) := by
      apply Grd_perm
      · simp
      · simp only [List.flatten_append, List.flatten_cons]
        exact List.Perm.append_left _ (List.Perm.append_right _ hp)
      · intros; trivial
      · simp only [List.mem_append, List.mem_cons]
        constructor
        · intro h b hb
          rcases hb with hb | rfl | hb
          · exact h b (Or.inl hb)
          · simp
          · exact h b (Or.inr (Or.inr hb))
        · intro h b hb
          rcases hb with hb | rfl | hb
          · exact h b (Or.inl hb)
          · simp
          · exact h b (Or.inr (Or.inr hb))
    unfold PsiG
    by_cases hG : Grd GV n (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C)
    · rw [if_pos (hg.mpr hG), if_pos hG]
      have hb := Grd_blocks hG
      simp only [List.map_append, List.map_cons]
      have hmem : ∀ blk ∈ B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C,
          GW.isHomog (listDeg blk) (G blk) :=
        fun blk hm => hGh blk (hb blk hm).1 (hb blk hm).2.1
      have hbb := hb (P ++ (dx, x) :: (dy, y) :: Q) (by simp)
      rw [listDeg_perm hp, hGs P dx x dy y Q hbb.2.2 hbb.2.1]
      apply LW.b_smul
      · exact mapped_homog G B (fun blk hm => hmem blk (by simp [hm]))
      · exact hmem _ (by simp)
      · exact mapped_homog G C (fun blk hm => hmem blk (by simp [hm]))
    · rw [if_neg (fun h => hG (hg.mp h)), if_neg hG, smul_zero]

theorem phiS_eq_SS (LW : LInfAlg K W GW) (G : List (Int × V) → W) (n : ℕ) (xs : List (Int × V))
    (hx : AllHomog GV xs) (hn : xs.length ≤ n) :
    phiS LW G xs = SS (K := K) (PsiG LW GV G n) xs := by
  unfold phiS SS
  congr 1
  apply List.map_congr_left
  intro q hq
  obtain ⟨hp, hne⟩ := part_struct xs q hq
  unfold PsiG
  by_cases h2 : 2 ≤ q.2.length
  · rw [if_pos h2, if_pos ⟨h2, by rw [hp.length_eq]; exact hn, hne, allHomog_perm GV hp.symm hx⟩]
  · rw [if_neg h2, if_neg (fun h => h2 h.1), smul_zero]


theorem listSum_add {α : Type} (f g : α → W) (l : List α) :
    listSum (l.map fun q => f q + g q) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih => simp only [List.map_cons, listSum, ih]; abel

theorem listSum_zero {α : Type} (l : List α) : listSum (l.map fun _ => (0 : W)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, listSum, ih, add_zero]

theorem listSum_congr {α : Type} {f g : α → W} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    listSum (l.map f) = listSum (l.map g) := by
  rw [List.map_congr_left h]

theorem listSum_comm {α β : Type} (A : List α) (B : List β) (f : α → β → W) :
    listSum (A.map fun a => listSum (B.map fun b => f a b)) =
      listSum (B.map fun b => listSum (A.map fun a => f a b)) := by
  induction A with
  | nil => simp only [List.map_nil, listSum]; rw [listSum_zero]
  | cons a A ih =>
    simp only [List.map_cons, listSum]
    rw [ih, listSum_add]

/-- Splits of a block list. -/
def spB : List (List (Int × V)) → List (Int × List (List (Int × V)) × List (List (Int × V)))
  | [] => [(0, [], [])]
  | b :: bs =>
    (spB bs).map (fun q => (q.1, b :: q.2.1, q.2.2)) ++
    (spB bs).map (fun q => (q.1 + listDeg b * listDeg q.2.1.flatten, q.2.1, b :: q.2.2))

def SpS (Θ : List (List (Int × V)) → List (List (Int × V)) → W) (bs : List (List (Int × V))) : W :=
  listSum ((spB bs).map fun q => sgn K q.1 • Θ q.2.1 q.2.2)

theorem SpS_nil (Θ : List (List (Int × V)) → List (List (Int × V)) → W) :
    SpS (K := K) Θ [] = Θ [] [] := by
  simp [SpS, spB, listSum, sgn_zero]

theorem SpS_cons (Θ : List (List (Int × V)) → List (List (Int × V)) → W) (b : List (Int × V))
    (bs : List (List (Int × V))) :
    SpS (K := K) Θ (b :: bs) = SpS (K := K) (fun σ τ => Θ (b :: σ) τ +
      sgn K (listDeg b * listDeg σ.flatten) • Θ σ (b :: τ)) bs := by
  unfold SpS
  simp only [spB, List.map_append, List.map_map, listSum_append]
  rw [← listSum_add]
  apply listSum_congr
  intro q _
  simp [sgn_add, mul_smul, smul_add]

theorem SpS_add (Θ1 Θ2 : List (List (Int × V)) → List (List (Int × V)) → W)
    (bs : List (List (Int × V))) :
    SpS (K := K) (fun σ τ => Θ1 σ τ + Θ2 σ τ) bs = SpS (K := K) Θ1 bs + SpS (K := K) Θ2 bs := by
  unfold SpS; rw [← listSum_add]; apply listSum_congr; intro q _; simp [smul_add]

theorem SpS_smul (c : K) (Θ : List (List (Int × V)) → List (List (Int × V)) → W)
    (bs : List (List (Int × V))) :
    SpS (K := K) (fun σ τ => c • Θ σ τ) bs = c • SpS (K := K) Θ bs := by
  unfold SpS; rw [← listSum_smul]; apply listSum_congr; intro q _
  simp only [Function.comp_apply]; rw [smul_comm]

theorem SpS_congr {Θ1 Θ2 : List (List (Int × V)) → List (List (Int × V)) → W}
    (h : ∀ σ τ, Θ1 σ τ = Θ2 σ τ) (bs : List (List (Int × V))) :
    SpS (K := K) Θ1 bs = SpS (K := K) Θ2 bs := by
  have : Θ1 = Θ2 := funext fun σ => funext fun τ => h σ τ
  rw [this]

theorem ins_deg (d : Int) (a : V) : ∀ (bs : List (List (Int × V))),
    ∀ q ∈ insertIntoBlocks d a bs, listDeg q.2.flatten = d + listDeg bs.flatten := by
  intro bs q hq
  rw [listDeg_perm (insert_struct d a bs q hq).1]
  rfl

theorem Ins_congr {d : Int} {a : V} {Ψ1 Ψ2 : List (List (Int × V)) → W}
    {bs : List (List (Int × V))} (h : ∀ q ∈ insertIntoBlocks d a bs, Ψ1 q.2 = Ψ2 q.2) :
    Ins (K := K) d a Ψ1 bs = Ins (K := K) d a Ψ2 bs := by
  unfold Ins; apply listSum_congr; intro q hq; rw [h q hq]

theorem Ins_zero (d : Int) (a : V) (bs : List (List (Int × V))) :
    Ins (K := K) d a (fun _ => (0 : W)) bs = 0 := by
  have := Ins_smul (K := K) d a 0 (fun _ => (0 : W)) bs
  simpa using this

/-- Insertion distributes over block splits. -/
theorem InsSpS (d : Int) (a : V) : ∀ (bs : List (List (Int × V)))
    (Θ : List (List (Int × V)) → List (List (Int × V)) → W),
    Ins (K := K) d a (SpS (K := K) Θ) bs =
      SpS (K := K) (fun σ τ => Ins (K := K) d a (fun σ' => Θ σ' τ) σ +
        sgn K (d * listDeg σ.flatten) • Ins (K := K) d a (fun τ' => Θ σ τ') τ) bs
  | [], Θ => by simp [Ins_nil, SpS_nil]
  | b :: bs, Θ => by
    rw [Ins_cons]
    have e1 : (fun bs' => SpS (K := K) Θ (b :: bs')) = SpS (K := K) (fun σ τ => Θ (b :: σ) τ +
        sgn K (listDeg b * listDeg σ.flatten) • Θ σ (b :: τ)) :=
      funext fun bs' => SpS_cons Θ b bs'
    rw [e1, InsSpS d a bs, SpS_cons, SpS_cons, ← SpS_smul, ← SpS_add]
    apply SpS_congr
    intro σ τ
    simp only [Ins_cons, List.flatten_cons, listDeg_append, listDeg_cons]
    rw [Ins_add, Ins_add]
    have e2 : Ins (K := K) d a (fun σ' => sgn K (listDeg b * listDeg σ'.flatten) • Θ σ' (b :: τ)) σ
        = sgn K (listDeg b * (d + listDeg σ.flatten)) • Ins (K := K) d a (fun σ' => Θ σ' (b :: τ)) σ := by
      rw [← Ins_smul]; apply Ins_congr; intro q hq; rw [ins_deg d a σ q hq]
    rw [e2, Ins_smul]
    simp only [smul_add, smul_smul]
    rcases sgn_pm (K := K) (d * listDeg b) with h1 | h1 <;>
    rcases sgn_pm (K := K) (d * listDeg σ.flatten) with h2 | h2 <;>
    rcases sgn_pm (K := K) (listDeg b * listDeg σ.flatten) with h3 | h3 <;>
    simp only [mul_add, add_mul, sgn_add, mul_comm (listDeg b) d, h1, h2, h3] <;> module


theorem ExtSpS (d : Int) (a : V) (Θ : List (List (Int × V)) → List (List (Int × V)) → W)
    (bs : List (List (Int × V))) :
    Ext (K := K) d a (SpS (K := K) Θ) bs =
      SpS (K := K) (fun σ τ => Ext (K := K) d a (fun σ' => Θ σ' τ) σ +
        sgn K (d * listDeg σ.flatten) • Ext (K := K) d a (fun τ' => Θ σ τ') τ) bs := by
  unfold Ext
  rw [SpS_cons, InsSpS, ← SpS_add]
  apply SpS_congr
  intro σ τ
  simp only [listDeg, add_zero, smul_add]
  abel

theorem SS_add (Ψ1 Ψ2 : List (List (Int × V)) → W) (xs : List (Int × V)) :
    SS (K := K) (fun bs => Ψ1 bs + Ψ2 bs) xs = SS (K := K) Ψ1 xs + SS (K := K) Ψ2 xs := by
  unfold SS; rw [← listSum_add]; apply listSum_congr; intro q _; simp [smul_add]

theorem SS_congr {Ψ1 Ψ2 : List (List (Int × V)) → W} {xs : List (Int × V)}
    (h : ∀ q ∈ partitions xs, Ψ1 q.2 = Ψ2 q.2) : SS (K := K) Ψ1 xs = SS (K := K) Ψ2 xs := by
  unfold SS; apply listSum_congr; intro q hq; rw [h q hq]

theorem SS_sum {α : Type} (L : List α) (c : α → K) (f : α → List (List (Int × V)) → W)
    (xs : List (Int × V)) :
    SS (K := K) (fun bs => listSum (L.map fun q => c q • f q bs)) xs =
      listSum (L.map fun q => c q • SS (K := K) (f q) xs) := by
  unfold SS
  calc _ = listSum ((partitions xs).map fun p =>
        listSum (L.map fun q => sgn K p.1 • c q • f q p.2)) :=
        listSum_congr (fun p _ => (listSum_smul _ _ _).symm)
    _ = listSum (L.map fun q => listSum ((partitions xs).map fun p =>
        sgn K p.1 • c q • f q p.2)) := listSum_comm _ _ _
    _ = _ := by
        apply listSum_congr; intro q _
        rw [← listSum_smul]; apply listSum_congr; intro p _
        rw [smul_comm]

theorem SS_Ext_comm (d : Int) (a : V) (Θ : List (List (Int × V)) → List (List (Int × V)) → W)
    (σ : List (List (Int × V))) (R : List (Int × V)) :
    SS (K := K) (fun τ => Ext (K := K) d a (fun σ' => Θ σ' τ) σ) R =
      Ext (K := K) d a (fun σ' => SS (K := K) (fun τ => Θ σ' τ) R) σ := by
  unfold Ext
  rw [SS_add]
  congr 1
  unfold Ins
  exact SS_sum _ (fun q : Int × List (List (Int × V)) => sgn K q.1) (fun q τ => Θ q.2 τ) R

theorem SS_nil (Ψ : List (List (Int × V)) → W) : SS (K := K) Ψ [] = Ψ [] := by
  simp [SS, partitions, listSum, sgn_zero]

theorem part_deg {xs : List (Int × V)} {q : Int × List (List (Int × V))}
    (hq : q ∈ partitions xs) : listDeg q.2.flatten = listDeg xs :=
  listDeg_perm (part_struct xs q hq).1

/-- Composition of partitions with block splits. -/
theorem C1 : ∀ (xs : List (Int × V)) (Θ : List (List (Int × V)) → List (List (Int × V)) → W),
    SS (K := K) (SpS (K := K) Θ) xs =
      listSum ((splits xs).map fun q =>
        sgn K q.1 • SS (K := K) (fun σ => SS (K := K) (fun τ => Θ σ τ) q.2.2) q.2.1)
  | [], Θ => by simp [SS_nil, SpS_nil, splits, listSum, sgn_zero]
  | (d, a) :: rest, Θ => by
    rw [SS_cons]
    have e1 : Ext (K := K) d a (SpS (K := K) Θ) = SpS (K := K) (fun σ τ =>
        Ext (K := K) d a (fun σ' => Θ σ' τ) σ +
        sgn K (d * listDeg σ.flatten) • Ext (K := K) d a (fun τ' => Θ σ τ') τ) :=
      funext fun bs => ExtSpS d a Θ bs
    rw [e1, C1 rest]
    simp only [splits, List.map_append, List.map_map, listSum_append]
    rw [← listSum_add]
    apply listSum_congr
    intro q _
    simp only [Function.comp_apply, SS_cons]
    simp only [SS_add, SS_smul, SS_Ext_comm]
    rw [smul_add, sgn_add, mul_smul]
    congr 2
    have : SS (K := K) (fun σ => sgn K (d * listDeg σ.flatten) •
        SS (K := K) (Ext (K := K) d a fun τ' => Θ σ τ') q.2.2) q.2.1 =
        SS (K := K) (fun σ => sgn K (d * listDeg q.2.1) •
        SS (K := K) (Ext (K := K) d a fun τ' => Θ σ τ') q.2.2) q.2.1 := by
      apply SS_congr; intro p hp; rw [part_deg hp]
    rw [this, SS_smul]


theorem SS_zero (xs : List (Int × V)) : SS (K := K) (fun _ => (0 : W)) xs = 0 := by
  have := SS_smul (K := K) (fun _ => (0 : W)) 0 xs
  simpa using this

theorem SS_comm (f : List (List (Int × V)) → List (List (Int × V)) → W) (U R : List (Int × V)) :
    SS (K := K) (fun σ => SS (K := K) (fun τ => f σ τ) R) U =
      SS (K := K) (fun τ => SS (K := K) (fun σ => f σ τ) U) R := by
  have := SS_sum (K := K) (partitions R) (fun q => sgn K q.1) (fun q σ => f σ q.2) U
  exact this

theorem C2 : ∀ (U : List (Int × V)) (g : List (Int × V) → W),
    SS (K := K) (fun σ => if σ.length ≤ 1 then g σ.flatten else 0) U = g U
  | [], g => by simp [SS_nil]
  | (d, a) :: U, g => by
    rw [SS_cons]
    have : Ext (K := K) d a (fun σ => if σ.length ≤ 1 then g σ.flatten else 0) =
        fun σ => if σ.length ≤ 1 then g ((d, a) :: σ.flatten) else 0 := by
      funext bs
      unfold Ext
      rcases bs with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · simp [Ins_nil]
      · simp [Ins_cons, Ins_nil]
      · have hz : (fun bs' => (if (b :: c :: bs').length ≤ 1 then g (b :: c :: bs').flatten
            else (0 : W))) = fun _ => 0 := by
          funext bs'; simp
        simp only [Ins_cons]
        rw [hz, Ins_zero]
        simp
    rw [this, C2 U (fun z => g ((d, a) :: z))]

theorem SpS_first : ∀ (bs : List (List (Int × V))) (f : List (List (Int × V)) → W),
    SpS (K := K) (fun σ τ => if σ = [] then f τ else 0) bs = f bs
  | [], f => by simp [SpS_nil]
  | b :: bs, f => by
    rw [SpS_cons]
    have : ∀ σ τ : List (List (Int × V)), ((if b :: σ = [] then f τ else 0) +
        sgn K (listDeg b * listDeg σ.flatten) • (if σ = [] then f (b :: τ) else 0)) =
        (if σ = [] then f (b :: τ) else 0) := by
      intro σ τ
      by_cases h : σ = []
      · subst h; simp [listDeg, sgn_zero]
      · simp [h]
    rw [SpS_congr this, SpS_first bs]

theorem C4a (dy : Int) (y : V) : ∀ (bs : List (List (Int × V))) (Ψ : List (List (Int × V)) → W),
    (∀ B b1 b2 C, Ψ (B ++ b2 :: b1 :: C) = sgn K (listDeg b1 * listDeg b2) • Ψ (B ++ b1 :: b2 :: C)) →
    Ext (K := K) dy y Ψ bs = SpS (K := K) (fun σ τ =>
      if σ.length ≤ 1 then Ψ (((dy, y) :: σ.flatten) :: τ) else 0) bs
  | [], Ψ, _ => by simp [Ext, Ins_nil, SpS_nil]
  | b :: bs, Ψ, hΨ => by
    rw [SpS_cons]
    have e1 : ∀ σ τ : List (List (Int × V)),
        ((if (b :: σ).length ≤ 1 then Ψ (((dy, y) :: (b :: σ).flatten) :: τ) else 0) +
        sgn K (listDeg b * listDeg σ.flatten) •
          (if σ.length ≤ 1 then Ψ (((dy, y) :: σ.flatten) :: b :: τ) else 0)) =
        (if σ = [] then Ψ (((dy, y) :: b) :: τ) else 0) +
        sgn K (dy * listDeg b) • (if σ.length ≤ 1 then Ψ (b :: ((dy, y) :: σ.flatten) :: τ)
          else 0) := by
      intro σ τ
      have hs := hΨ [] b ((dy, y) :: σ.flatten) τ
      simp only [List.nil_append] at hs
      by_cases h0 : σ = []
      · subst h0
        have hs' : Ψ ([(dy, y)] :: b :: τ) = sgn K (listDeg b * dy) • Ψ (b :: [(dy, y)] :: τ) := by
          simpa [listDeg] using hs
        simp [listDeg, sgn_zero, hs', mul_comm (listDeg b) dy]
      · have hl : ¬ (b :: σ).length ≤ 1 := by
          rcases σ with _ | ⟨s, σ⟩
          · exact absurd rfl h0
          · simp
        rw [if_neg hl, if_neg h0, zero_add, zero_add]
        split_ifs
        · rw [hs, smul_smul, listDeg_cons]
          congr 1
          rcases sgn_pm (K := K) (dy * listDeg b) with h1 | h1 <;>
          rcases sgn_pm (K := K) (listDeg b * listDeg σ.flatten) with h2 | h2 <;>
          simp only [mul_add, sgn_add, mul_comm (listDeg b) dy, h1, h2] <;> ring
        · simp
    rw [SpS_congr e1, SpS_add, SpS_first, SpS_smul]
    rw [← C4a dy y bs (fun bs' => Ψ (b :: bs')) (fun B b1 b2 C => hΨ (b :: B) b1 b2 C)]
    unfold Ext
    rw [Ins_cons]
    have hs := hΨ [] [(dy, y)] b bs
    simp only [List.nil_append, listDeg, add_zero] at hs
    beta_reduce
    rw [hs, smul_add, smul_smul, sgn_mul_self, one_smul]
    abel

theorem SS_if (c : Prop) [Decidable c] (f : List (List (Int × V)) → W) (R : List (Int × V)) :
    SS (K := K) (fun τ => if c then f τ else 0) R = if c then SS (K := K) f R else 0 := by
  split_ifs
  · rfl
  · exact SS_zero R

theorem C4 (dy : Int) (y : V) (r : List (Int × V)) (Ψ : List (List (Int × V)) → W)
    (hΨ : ∀ B b1 b2 C, Ψ (B ++ b2 :: b1 :: C) =
      sgn K (listDeg b1 * listDeg b2) • Ψ (B ++ b1 :: b2 :: C)) :
    SS (K := K) Ψ ((dy, y) :: r) = listSum ((splits r).map fun q =>
      sgn K q.1 • SS (K := K) (fun τ => Ψ (((dy, y) :: q.2.1) :: τ)) q.2.2) := by
  rw [SS_cons]
  have : Ext (K := K) dy y Ψ = SpS (K := K) (fun σ τ =>
      if σ.length ≤ 1 then Ψ (((dy, y) :: σ.flatten) :: τ) else 0) :=
    funext fun bs => C4a dy y bs Ψ hΨ
  rw [this, C1]
  apply listSum_congr
  intro q _
  congr 1
  simp only [SS_if]
  exact C2 q.2.1 (fun z => SS (K := K) (fun τ => Ψ (((dy, y) :: z) :: τ)) q.2.2)


theorem split_perm {α : Type} : ∀ (xs : List (Int × α)), ∀ q ∈ splits xs,
    (q.2.1 ++ q.2.2).Perm xs
  | [] => by simp [splits]
  | (d, x) :: rest => by
    intro q hq
    simp only [splits, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (split_perm rest p hp).cons _
    · exact List.perm_middle.trans ((split_perm rest p hp).cons _)

theorem split_deg {α : Type} {xs : List (Int × α)} {q} (hq : q ∈ splits xs) :
    listDeg q.2.1 + listDeg q.2.2 = listDeg xs := by
  rw [← listDeg_append]; exact listDeg_perm (split_perm xs q hq)

theorem splits_last {α : Type} : ∀ (xs : List (Int × α)) (g : Int → List (Int × α) → W),
    listSum ((splits xs).map fun q => if q.2.2 = [] then g q.1 q.2.1 else 0) = g 0 xs
  | [], g => by simp [splits, listSum]
  | (d, x) :: rest, g => by
    simp only [splits, List.map_append, List.map_map, listSum_append]
    have h2 : listSum ((splits rest).map ((fun q : Int × List (Int × α) × List (Int × α) =>
        if q.2.2 = [] then g q.1 q.2.1 else 0) ∘ fun q =>
        (q.1 + d * listDeg q.2.1, q.2.1, (d, x) :: q.2.2))) = 0 := by
      rw [listSum_congr (g := fun _ => (0 : W)) (fun q _ => by simp), listSum_zero]
    rw [h2, add_zero]
    exact splits_last rest (fun e l => g e ((d, x) :: l))

theorem smul_listSum {α : Type} (c : K) (f : α → W) (l : List α) :
    c • listSum (l.map f) = listSum (l.map fun q => c • f q) := (listSum_smul c f l).symm

theorem add_listSum {α : Type} (f g : α → W) (l : List α) :
    listSum (l.map f) + listSum (l.map g) = listSum (l.map fun q => f q + g q) :=
  (listSum_add f g l).symm

/-- Left-nested triple splits. -/
def T3L (f : List (Int × V) → List (Int × V) → List (Int × V) → W) (xs : List (Int × V)) : W :=
  listSum ((splits xs).map fun q => sgn K q.1 •
    listSum ((splits q.2.1).map fun p => sgn K p.1 • f p.2.1 p.2.2 q.2.2))

/-- Right-nested triple splits. -/
def T3R (f : List (Int × V) → List (Int × V) → List (Int × V) → W) (xs : List (Int × V)) : W :=
  listSum ((splits xs).map fun q => sgn K q.1 •
    listSum ((splits q.2.2).map fun p => sgn K p.1 • f q.2.1 p.2.1 p.2.2))

theorem T3L_cons (f : List (Int × V) → List (Int × V) → List (Int × V) → W) (d : Int) (a : V)
    (rest : List (Int × V)) :
    T3L (K := K) f ((d, a) :: rest) = T3L (K := K) (fun l m R => f ((d, a) :: l) m R +
      sgn K (d * listDeg l) • f l ((d, a) :: m) R +
      sgn K (d * (listDeg l + listDeg m)) • f l m ((d, a) :: R)) rest := by
  unfold T3L
  simp only [splits, List.map_append, List.map_map, listSum_append, Function.comp_def]
  simp only [smul_listSum, add_listSum, smul_add]
  apply listSum_congr
  intro q _
  try simp only [smul_listSum, add_listSum, smul_add]
  apply listSum_congr
  intro p hp
  rw [← split_deg hp]
  simp only [sgn_add, mul_add, smul_add, smul_smul]
  module

theorem T3R_cons (f : List (Int × V) → List (Int × V) → List (Int × V) → W) (d : Int) (a : V)
    (rest : List (Int × V)) :
    T3R (K := K) f ((d, a) :: rest) = T3R (K := K) (fun l m R => f ((d, a) :: l) m R +
      sgn K (d * listDeg l) • f l ((d, a) :: m) R +
      sgn K (d * (listDeg l + listDeg m)) • f l m ((d, a) :: R)) rest := by
  unfold T3R
  simp only [splits, List.map_append, List.map_map, listSum_append, Function.comp_def]
  simp only [smul_listSum, add_listSum, smul_add]
  apply listSum_congr
  intro q _
  try simp only [smul_listSum, add_listSum, smul_add]
  apply listSum_congr
  intro p _
  simp only [sgn_add, mul_add, smul_add, smul_smul]
  module

theorem C3 : ∀ (xs : List (Int × V)) (f : List (Int × V) → List (Int × V) → List (Int × V) → W),
    T3L (K := K) f xs = T3R (K := K) f xs
  | [], f => by simp [T3L, T3R, splits, listSum, sgn_zero]
  | (d, a) :: rest, f => by rw [T3L_cons, T3R_cons, C3 rest]

theorem b_sum {α : Type} (LW : LInfAlg K W GW) (e : Int) (T : List (Int × W)) (hT : AllHomog GW T)
    (c : α → K) (w : α → W) : ∀ (L : List α), (∀ q ∈ L, GW.isHomog e (w q)) →
    LW.b ((e, listSum (L.map fun q => c q • w q)) :: T) =
      listSum (L.map fun q => c q • LW.b ((e, w q) :: T))
  | [], _ => by
    have := LW.b_smul [] e 0 0 T trivial (GW.homog_zero e) hT
    simpa [listSum] using this
  | q :: L, h => by
    have hL : GW.isHomog e (listSum (L.map fun q => c q • w q)) := by
      apply listSum_homog
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      exact GW.homog_smul _ _ _ (h r (by simp [hr]))
    simp only [List.map_cons, listSum]
    have := b_lin LW [] e (c q) (w q) _ T trivial (h q (by simp)) hL hT
    simp only [List.nil_append] at this
    rw [this, b_sum LW e T hT c w L (fun r hr => h r (by simp [hr]))]

theorem splits_mapB (G : List (Int × V) → W) : ∀ bs : List (List (Int × V)),
    splits (bs.map fun blk => (listDeg blk, G blk)) =
      (spB bs).map fun q => (q.1, q.2.1.map (fun blk => (listDeg blk, G blk)),
        q.2.2.map (fun blk => (listDeg blk, G blk)))
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, splits, spB, splits_mapB G bs, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [listDeg_blocks]

theorem jac_blocks (LW : LInfAlg K W GW) (G : List (Int × V) → W) (bs : List (List (Int × V)))
    (hne : bs ≠ []) (hh : AllHomog GW (bs.map fun blk => (listDeg blk, G blk))) :
    SpS (K := K) (fun σ τ => if σ = [] then 0 else
      LW.b ((listDeg σ.flatten + 1, LW.b (σ.map fun blk => (listDeg blk, G blk))) ::
        τ.map fun blk => (listDeg blk, G blk))) bs = 0 := by
  have := LW.jacobi _ hh (by simpa using hne)
  rw [splits_mapB, List.map_map] at this
  refine Eq.trans ?_ this
  unfold SpS
  apply listSum_congr
  intro q _
  by_cases h : q.2.1 = []
  · simp [h]
  · simp only [Function.comp_apply, List.isEmpty_map]
    simp [h, listDeg_blocks]

/-- The full partition sum. -/
def Efull (LW : LInfAlg K W GW) (G : List (Int × V) → W) (zs : List (Int × V)) : W :=
  SS (K := K) (fun bs => LW.b (bs.map fun blk => (listDeg blk, G blk))) zs

theorem phiS_SS (LW : LInfAlg K W GW) (G : List (Int × V) → W) (zs : List (Int × V)) :
    phiS LW G zs = SS (K := K) (fun bs => if 2 ≤ bs.length then
      LW.b (bs.map fun blk => (listDeg blk, G blk)) else 0) zs := by
  unfold phiS SS
  apply listSum_congr
  intro q _
  by_cases h : 2 ≤ q.2.length <;> simp [h]

theorem E_split (LW : LInfAlg K W GW) (G : List (Int × V) → W) (zs : List (Int × V))
    (hz : zs ≠ []) :
    Efull (K := K) LW G zs = LW.b [(listDeg zs, G zs)] + phiS LW G zs := by
  unfold Efull
  rw [phiS_SS, ← C2 (K := K) zs (fun z => LW.b [(listDeg z, G z)]), ← SS_add]
  apply SS_congr
  intro q hq
  obtain ⟨hp, hne⟩ := part_struct zs q hq
  rcases hq2 : q.2 with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · rw [hq2] at hp; simp at hp; exact absurd hp hz
  · simp
  · simp


/-- Right side of the morphism equation. -/
def RrS (G : List (Int × V) → W) (Bv : List (Int × V) → V) (zs : List (Int × V)) : W :=
  listSum ((splits zs).map fun q =>
    if q.2.1 = [] then 0 else sgn K q.1 • G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2))

theorem split_homog {xs : List (Int × V)} (hx : AllHomog GV xs) {q} (hq : q ∈ splits xs) :
    AllHomog GV q.2.1 ∧ AllHomog GV q.2.2 := by
  have hp := split_perm xs q hq
  have h := allHomog_perm GV hp.symm hx
  rw [allHomog_iff] at h ⊢
  rw [allHomog_iff]
  exact ⟨fun r hr => h r (by simp [hr]), fun r hr => h r (by simp [hr])⟩

theorem split_len {α : Type} {xs : List (Int × α)} {q} (hq : q ∈ splits xs) :
    q.2.1.length + q.2.2.length = xs.length := by
  rw [← List.length_append]; exact (split_perm xs q hq).length_eq

theorem tag_homog (G : List (Int × V) → W)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    {R : List (Int × V)} (hR : AllHomog GV R) {t} (ht : t ∈ partitions R) :
    AllHomog GW (t.2.map fun blk => (listDeg blk, G blk)) :=
  mapped_homog G t.2 (fun blk hb => hGh blk ((part_struct R t ht).2 blk hb)
    (allHomog_sub GV hR (block_sub ht hb)))

theorem b_zero_first (LW : LInfAlg K W GW) (e : Int) (T : List (Int × W)) (hT : AllHomog GW T) :
    LW.b ((e, 0) :: T) = 0 := by
  have := b_sum LW e T hT (fun _ : Unit => (1 : K)) (fun _ => (0 : W)) [] (by simp)
  simpa [listSum] using this

theorem Efull_nil (LW : LInfAlg K W GW) (G : List (Int × V) → W) :
    Efull (K := K) LW G [] = 0 := by
  simp [Efull, SS_nil, LW.b_nil]

theorem RrS_nil (G : List (Int × V) → W) (Bv : List (Int × V) → V) :
    RrS (K := K) G Bv [] = 0 := by
  simp [RrS, splits, listSum]

theorem Efull_homog (LW : LInfAlg K W GW) (G : List (Int × V) → W)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (U : List (Int × V)) (hU : AllHomog GV U) (hne : U ≠ []) :
    GW.isHomog (listDeg U + 1) (Efull (K := K) LW G U) := by
  unfold Efull SS
  apply listSum_homog
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  apply GW.homog_smul
  have hd := listDeg_blocks G p.2
  rw [part_deg hp] at hd
  rw [← hd]
  apply LW.b_homog _ (tag_homog G hGh hU hp)
  intro h
  have h2 : p.2 = [] := List.map_eq_nil_iff.mp h
  have := (part_struct U p hp).1
  rw [h2] at this; simp at this; first | exact hne this | exact hne this.symm

theorem RrS_homog (G : List (Int × V) → W) (Bv : List (Int × V) → V)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hBh : ∀ l : List (Int × V), AllHomog GV l → GV.isHomog (listDeg l + 1) (Bv l))
    (U : List (Int × V)) (hU : AllHomog GV U) :
    GW.isHomog (listDeg U + 1) (RrS (K := K) G Bv U) := by
  unfold RrS
  apply listSum_homog
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  split_ifs
  · exact GW.homog_zero _
  · apply GW.homog_smul
    obtain ⟨h1, h2⟩ := split_homog hU hp
    have := hGh ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2) (by simp) ⟨hBh _ h1, h2⟩
    rw [listDeg_cons, ← split_deg hp] at *
    convert this using 1
    ring

/-- Step A: the Jacobi identity of W summed over partitions. -/
theorem stepA (LW : LInfAlg K W GW) (G : List (Int × V) → W)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (xs : List (Int × V)) (hx : AllHomog GV xs) (hne : xs ≠ []) :
    listSum ((splits xs).map fun q => sgn K q.1 • SS (K := K) (fun τ =>
      LW.b ((listDeg q.2.1 + 1, Efull (K := K) LW G q.2.1) ::
        τ.map fun blk => (listDeg blk, G blk))) q.2.2) = 0 := by
  have h0 : SS (K := K) (SpS (K := K) (fun σ τ => if σ = [] then 0 else
      LW.b ((listDeg σ.flatten + 1, LW.b (σ.map fun blk => (listDeg blk, G blk))) ::
        τ.map fun blk => (listDeg blk, G blk)))) xs = 0 := by
    refine Eq.trans (SS_congr (Ψ2 := fun _ => (0 : W)) ?_) (SS_zero xs)
    intro q hq
    apply jac_blocks
    · intro h
      have := (part_struct xs q hq).1
      rw [h] at this; simp at this; first | exact hne this | exact hne this.symm
    · exact tag_homog G hGh hx hq
  rw [C1] at h0
  rw [← h0]
  apply listSum_congr
  intro q hq
  congr 1
  obtain ⟨hU, hR⟩ := split_homog hx hq
  rw [SS_comm]
  apply SS_congr
  intro t ht
  have hT := tag_homog G hGh hR ht
  by_cases hU0 : q.2.1 = []
  · rw [hU0, SS_nil, Efull_nil, b_zero_first LW _ _ hT]
    simp
  · unfold Efull SS
    rw [b_sum LW _ _ hT]
    · apply listSum_congr
      intro p hp
      have hpne : p.2 ≠ [] := by
        intro h
        have := (part_struct q.2.1 p hp).1
        rw [h] at this; simp at this; first | exact hU0 this | exact hU0 this.symm
      beta_reduce
      rw [if_neg hpne, part_deg hp]
    · intro p hp
      have hd := listDeg_blocks G p.2
      rw [part_deg hp] at hd
      rw [← hd]
      apply LW.b_homog _ (tag_homog G hGh hU hp)
      intro h
      have h2 : p.2 = [] := List.map_eq_nil_iff.mp h
      have := (part_struct q.2.1 p hp).1
      rw [h2] at this; simp at this; first | exact hU0 this | exact hU0 this.symm


theorem Efull_homog' (LW : LInfAlg K W GW) (G : List (Int × V) → W)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (U : List (Int × V)) (hU : AllHomog GV U) :
    GW.isHomog (listDeg U + 1) (Efull (K := K) LW G U) := by
  by_cases h : U = []
  · rw [h, Efull_nil]; exact GW.homog_zero _
  · exact Efull_homog LW G hGh U hU h

theorem stepB (LW : LInfAlg K W GW) (G : List (Int × V) → W) (Bv : List (Int × V) → V)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hBh : ∀ l : List (Int × V), AllHomog GV l → GV.isHomog (listDeg l + 1) (Bv l))
    (xs : List (Int × V)) (hx : AllHomog GV xs)
    (IH : ∀ U : List (Int × V), U.length < xs.length → AllHomog GV U → U ≠ [] →
      Efull (K := K) LW G U = RrS (K := K) G Bv U) :
    listSum ((splits xs).map fun q => sgn K q.1 • SS (K := K) (fun τ =>
      LW.b ((listDeg q.2.1 + 1, Efull (K := K) LW G q.2.1) ::
        τ.map fun blk => (listDeg blk, G blk))) q.2.2) =
    listSum ((splits xs).map fun q => sgn K q.1 • SS (K := K) (fun τ =>
      LW.b ((listDeg q.2.1 + 1, RrS (K := K) G Bv q.2.1) ::
        τ.map fun blk => (listDeg blk, G blk))) q.2.2) +
    LW.b [(listDeg xs + 1, Efull (K := K) LW G xs - RrS (K := K) G Bv xs)] := by
  have hl := splits_last xs (fun e U => sgn K e •
    LW.b [(listDeg U + 1, Efull (K := K) LW G U - RrS (K := K) G Bv U)])
  simp only [sgn_zero, one_smul] at hl
  rw [← hl, ← listSum_add]
  apply listSum_congr
  intro q hq
  obtain ⟨hU, hR⟩ := split_homog hx hq
  by_cases hR0 : q.2.2 = []
  · rw [if_pos hR0, hR0, SS_nil, SS_nil]
    simp only [List.map_nil]
    rw [← smul_add]
    congr 1
    have hE := Efull_homog' LW G hGh q.2.1 hU
    have hRr := RrS_homog (K := K) G Bv hGh hBh q.2.1 hU
    have := b_lin LW [] (listDeg q.2.1 + 1) 1 (RrS (K := K) G Bv q.2.1)
      (Efull (K := K) LW G q.2.1 - RrS (K := K) G Bv q.2.1) [] trivial hRr
      (by rw [sub_eq_add_neg]; exact GW.homog_add _ _ _ hE (GW.homog_neg _ _ hRr)) trivial
    simp only [List.nil_append, one_smul, add_sub_cancel] at this
    exact this
  · rw [if_neg hR0, add_zero]
    have hEq : Efull (K := K) LW G q.2.1 = RrS (K := K) G Bv q.2.1 := by
      by_cases hU0 : q.2.1 = []
      · rw [hU0, Efull_nil, RrS_nil]
      · apply IH _ _ hU hU0
        have := split_len hq
        have : 0 < q.2.2.length := List.length_pos_iff.mpr hR0
        omega
    rw [hEq]

open Classical in
/-- Guarded full block-list function. -/
noncomputable def PsiF (LW : LInfAlg K W GW) (GV : Grading K V) (G : List (Int × V) → W)
    (bs : List (List (Int × V))) : W :=
  if (∀ b ∈ bs, b ≠ []) ∧ AllHomog GV bs.flatten then
    LW.b (bs.map fun blk => (listDeg blk, G blk)) else 0

theorem PsiF_sym (LW : LInfAlg K W GW) (G : List (Int × V) → W)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk)) :
    ∀ B b1 b2 C, PsiF LW GV G (B ++ b2 :: b1 :: C) =
      sgn K (listDeg b1 * listDeg b2) • PsiF LW GV G (B ++ b1 :: b2 :: C) := by
  intro B b1 b2 C
  have hp : (B ++ b2 :: b1 :: C).flatten.Perm (B ++ b1 :: b2 :: C).flatten := by
    simp only [List.flatten_append, List.flatten_cons]
    exact List.Perm.append_left _ (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm)
  have hm : ∀ b, b ∈ B ++ b2 :: b1 :: C ↔ b ∈ B ++ b1 :: b2 :: C := by
    intro b; simp only [List.mem_append, List.mem_cons]; tauto
  have hg : ((∀ b ∈ B ++ b2 :: b1 :: C, b ≠ []) ∧ AllHomog GV (B ++ b2 :: b1 :: C).flatten) ↔
      ((∀ b ∈ B ++ b1 :: b2 :: C, b ≠ []) ∧ AllHomog GV (B ++ b1 :: b2 :: C).flatten) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => h1 b ((hm b).mpr hb), allHomog_perm GV hp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => h1 b ((hm b).mp hb), allHomog_perm GV hp.symm h2⟩
  unfold PsiF
  by_cases hG : (∀ b ∈ B ++ b1 :: b2 :: C, b ≠ []) ∧ AllHomog GV (B ++ b1 :: b2 :: C).flatten
  · rw [if_pos (hg.mpr hG), if_pos hG]
    have hmem : ∀ blk ∈ B ++ b1 :: b2 :: C, GW.isHomog (listDeg blk) (G blk) :=
      fun blk hb => hGh blk (hG.1 blk hb)
        (allHomog_sub GV hG.2 (fun y hy => List.mem_flatten.mpr ⟨blk, hb, hy⟩))
    simp only [List.map_append, List.map_cons]
    apply LW.b_symm
    · exact mapped_homog G B (fun blk hm => hmem blk (by simp [hm]))
    · exact hmem b1 (by simp)
    · exact hmem b2 (by simp)
    · exact mapped_homog G C (fun blk hm => hmem blk (by simp [hm]))
  · rw [if_neg (fun h => hG (hg.mp h)), if_neg hG, smul_zero]

theorem Efull_PsiF (LW : LInfAlg K W GW) (G : List (Int × V) → W) (zs : List (Int × V))
    (hz : AllHomog GV zs) : Efull (K := K) LW G zs = SS (K := K) (PsiF LW GV G) zs := by
  unfold Efull
  apply SS_congr
  intro q hq
  obtain ⟨hp, hne⟩ := part_struct zs q hq
  unfold PsiF
  rw [if_pos ⟨hne, allHomog_perm GV hp.symm hz⟩]

theorem stepC (LW : LInfAlg K W GW) (G : List (Int × V) → W) (Bv : List (Int × V) → V)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hBh : ∀ l : List (Int × V), AllHomog GV l → GV.isHomog (listDeg l + 1) (Bv l))
    (xs : List (Int × V)) (hx : AllHomog GV xs) :
    listSum ((splits xs).map fun q => sgn K q.1 • SS (K := K) (fun τ =>
      LW.b ((listDeg q.2.1 + 1, RrS (K := K) G Bv q.2.1) ::
        τ.map fun blk => (listDeg blk, G blk))) q.2.2) =
    listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • Efull (K := K) LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) := by
  let f : List (Int × V) → List (Int × V) → List (Int × V) → W := fun l m R =>
    (if l = [] then (0 : K) else 1) • SS (K := K) (fun τ =>
      LW.b ((listDeg ((listDeg l + 1, Bv l) :: m), G ((listDeg l + 1, Bv l) :: m)) ::
        τ.map fun blk => (listDeg blk, G blk))) R
  have h1 : listSum ((splits xs).map fun q => sgn K q.1 • SS (K := K) (fun τ =>
      LW.b ((listDeg q.2.1 + 1, RrS (K := K) G Bv q.2.1) ::
        τ.map fun blk => (listDeg blk, G blk))) q.2.2) = T3L (K := K) f xs := by
    unfold T3L
    apply listSum_congr
    intro q hq
    congr 1
    obtain ⟨hU, hR⟩ := split_homog hx hq
    unfold RrS
    have e : listSum ((splits q.2.1).map fun p => if p.2.1 = [] then 0 else
        sgn K p.1 • G ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2)) =
        listSum ((splits q.2.1).map fun p => sgn K p.1 •
          ((if p.2.1 = [] then (0 : K) else 1) • G ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2))) := by
      apply listSum_congr; intro p _; split_ifs <;> simp
    rw [e]
    have hw : ∀ p ∈ splits q.2.1, GW.isHomog (listDeg q.2.1 + 1)
        ((if p.2.1 = [] then (0 : K) else 1) • G ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2)) := by
      intro p hp
      apply GW.homog_smul
      obtain ⟨h1, h2⟩ := split_homog hU hp
      have := hGh ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2) (by simp) ⟨hBh _ h1, h2⟩
      rw [listDeg_cons, ← split_deg hp] at *
      convert this using 1
      ring
    rw [SS_congr (Ψ2 := fun τ => listSum ((splits q.2.1).map fun p => sgn K p.1 •
        LW.b ((listDeg q.2.1 + 1, (if p.2.1 = [] then (0 : K) else 1) •
          G ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2)) :: τ.map fun blk => (listDeg blk, G blk))))]
    · rw [SS_sum]
      apply listSum_congr
      intro p hp
      congr 1
      obtain ⟨h1, h2⟩ := split_homog hU hp
      show _ = (if p.2.1 = [] then (0 : K) else 1) • _
      rw [← SS_smul]
      apply SS_congr
      intro t ht
      have hT := tag_homog G hGh hR ht
      have hd : listDeg q.2.1 + 1 = listDeg ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2) := by
        rw [listDeg_cons, ← split_deg hp]; ring
      rw [hd]
      have := LW.b_smul [] _ (if p.2.1 = [] then (0 : K) else 1)
        (G ((listDeg p.2.1 + 1, Bv p.2.1) :: p.2.2)) _ trivial
        (hGh _ (by simp) ⟨hBh _ h1, h2⟩) hT
      simpa using this
    · intro t ht
      exact b_sum LW _ _ (tag_homog G hGh hR ht) _ _ _ hw
  rw [h1, C3]
  unfold T3R
  apply listSum_congr
  intro q hq
  obtain ⟨hl, hr⟩ := split_homog hx hq
  by_cases hl0 : q.2.1 = []
  · rw [if_pos hl0]
    have : ∀ p ∈ splits q.2.2, sgn K p.1 • f q.2.1 p.2.1 p.2.2 = 0 := by
      intro p _; simp [f, hl0]
    rw [listSum_congr this, listSum_zero, smul_zero]
  · rw [if_neg hl0]
    congr 1
    have hy : GV.isHomog (listDeg q.2.1 + 1) (Bv q.2.1) := hBh _ hl
    rw [Efull_PsiF (GV := GV) LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2) ⟨hy, hr⟩,
      C4 _ _ _ _ (PsiF_sym LW G hGh)]
    apply listSum_congr
    intro p hp
    congr 1
    simp only [f, if_neg hl0, one_smul]
    apply SS_congr
    intro t ht
    obtain ⟨hm, hR⟩ := split_homog hr hp
    obtain ⟨tp, tne⟩ := part_struct p.2.2 t ht
    unfold PsiF
    rw [if_pos]
    · simp
    · constructor
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp
        · exact tne b hb
      · rw [allHomog_iff]
        intro r hr'
        simp only [List.flatten_cons, List.mem_cons, List.mem_append] at hr'
        rw [allHomog_iff] at hm hR
        rcases hr' with (rfl | hr') | hr'
        · exact hy
        · exact hm r hr'
        · exact hR r (tp.subset hr')

theorem stepD (LW : LInfAlg K W GW) (G : List (Int × V) → W) (Bv : List (Int × V) → V)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hBh : ∀ l : List (Int × V), AllHomog GV l → GV.isHomog (listDeg l + 1) (Bv l))
    (xs : List (Int × V)) (hx : AllHomog GV xs) :
    listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • Efull (K := K) LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) =
    LW.b [(listDeg xs + 1, RrS (K := K) G Bv xs)] +
    listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • phiS LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) := by
  unfold RrS
  have e : listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) =
      listSum ((splits xs).map fun q => (if q.2.1 = [] then (0 : K) else sgn K q.1) •
        G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) := by
    apply listSum_congr; intro q _; split_ifs <;> simp
  rw [e, b_sum LW _ [] trivial]
  · rw [← listSum_add]
    apply listSum_congr
    intro q hq
    obtain ⟨hl, hr⟩ := split_homog hx hq
    by_cases hl0 : q.2.1 = []
    · simp [hl0]
    · simp only [if_neg hl0]
      rw [E_split LW G _ (by simp), ← smul_add]
      congr 3
      rw [listDeg_cons, ← split_deg hq]; ring
  · intro q hq
    obtain ⟨hl, hr⟩ := split_homog hx hq
    have := hGh ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2) (by simp) ⟨hBh _ hl, hr⟩
    rw [listDeg_cons, ← split_deg hq] at *
    convert this using 1
    ring

theorem b1sq (LW : LInfAlg K W GW) (d : Int) (w : W) (hw : GW.isHomog d w) :
    LW.b [(d + 1, LW.b [(d, w)])] = 0 := by
  have := LW.jacobi [(d, w)] ⟨hw, trivial⟩ (by simp)
  simpa [splits, listSum, listDeg, sgn_zero] using this

theorem key (LW : LInfAlg K W GW) (G : List (Int × V) → W) (Bv : List (Int × V) → V)
    (hGh : ∀ blk : List (Int × V), blk ≠ [] → AllHomog GV blk → GW.isHomog (listDeg blk) (G blk))
    (hBh : ∀ l : List (Int × V), AllHomog GV l → GV.isHomog (listDeg l + 1) (Bv l))
    (xs : List (Int × V)) (hx : AllHomog GV xs) (hne : xs ≠ [])
    (IH : ∀ U : List (Int × V), U.length < xs.length → AllHomog GV U → U ≠ [] →
      Efull (K := K) LW G U = RrS (K := K) G Bv U) :
    LW.b [(listDeg xs + 1, phiS LW G xs)] +
    listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • phiS LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) = 0 := by
  have A := stepA (K := K) LW G hGh xs hx hne
  rw [stepB LW G Bv hGh hBh xs hx IH, stepC LW G Bv hGh hBh xs hx,
    stepD LW G Bv hGh hBh xs hx] at A
  have hE := Efull_homog' (K := K) LW G hGh xs hx
  have hRr := RrS_homog (K := K) G Bv hGh hBh xs hx
  have hG := hGh xs hne hx
  have hP : GW.isHomog (listDeg xs + 1) (phiS LW G xs) :=
    phiS_homog LW G xs hx (fun blk hb _ hs => hGh blk hb (allHomog_sub GV hx hs))
  have l1 := b_lin LW [] (listDeg xs + 1) 1 (RrS (K := K) G Bv xs)
    (Efull (K := K) LW G xs - RrS (K := K) G Bv xs) [] trivial hRr
    (by rw [sub_eq_add_neg]; exact GW.homog_add _ _ _ hE (GW.homog_neg _ _ hRr)) trivial
  simp only [List.nil_append, one_smul, add_sub_cancel] at l1
  have l2 := b_lin LW [] (listDeg xs + 1) 1 (LW.b [(listDeg xs, G xs)]) (phiS LW G xs) []
    trivial (LW.b_homog [(listDeg xs, G xs)] ⟨by simpa [listDeg] using hG, trivial⟩ (by simp)
      |> fun h => by simpa [listDeg] using h) hP trivial
  simp only [List.nil_append, one_smul] at l2
  have l3 : LW.b [(listDeg xs + 1, Efull (K := K) LW G xs)] =
      LW.b [(listDeg xs + 1, phiS LW G xs)] := by
    rw [E_split LW G xs hne, l2, b1sq LW _ _ hG, zero_add]
  calc _ = LW.b [(listDeg xs + 1, RrS (K := K) G Bv xs)] +
        listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
          sgn K q.1 • phiS LW G ((listDeg q.2.1 + 1, Bv q.2.1) :: q.2.2)) +
        LW.b [(listDeg xs + 1, Efull (K := K) LW G xs - RrS (K := K) G Bv xs)] := by
          rw [← l3, l1]; abel
    _ = 0 := A


theorem SS_move (Ψ : List (List (Int × V)) → W) (h : SymP (K := K) Ψ) (d : Int) (a : V) :
    ∀ (L P : List (Int × V)),
    SS (K := K) Ψ (P ++ (d, a) :: L) = sgn K (d * listDeg L) • SS (K := K) Ψ (P ++ L ++ [(d, a)])
  | [], P => by simp [listDeg, sgn_zero]
  | (e, z) :: L, P => by
    rw [SS_swap P Ψ h e z d a L]
    have := SS_move Ψ h d a L (P ++ [(e, z)])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [this, smul_smul, listDeg_cons]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    congr 1
    rw [mul_add, sgn_add, mul_comm e d]

theorem b_move (LW : LInfAlg K W GW) (dw : Int) (w : W) (hw : GW.isHomog dw w) :
    ∀ (L P : List (Int × W)), AllHomog GW P → AllHomog GW L →
    LW.b (P ++ (dw, w) :: L) = sgn K (dw * listDeg L) • LW.b (P ++ L ++ [(dw, w)])
  | [], P, _, _ => by simp [listDeg, sgn_zero]
  | (e, z) :: L, P, hP, hL => by
    rw [LW.b_symm P e z dw w L hP hL.1 hw hL.2]
    have hP' : AllHomog GW (P ++ [(e, z)]) := by
      rw [allHomog_iff] at hP ⊢
      intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hP r hr
      · exact hL.1
    have := b_move LW dw w hw L (P ++ [(e, z)]) hP' hL.2
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [this, smul_smul, listDeg_cons]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    congr 1
    rw [mul_add, sgn_add, mul_comm e dw]

theorem splits_first {α : Type} : ∀ (xs : List (Int × α)) (g : Int → List (Int × α) → W),
    listSum ((splits xs).map fun q => if q.2.1 = [] then g q.1 q.2.2 else 0) = g 0 xs
  | [], g => by simp [splits, listSum]
  | (d, x) :: rest, g => by
    simp only [splits, List.map_append, List.map_map, listSum_append]
    have h1 : listSum ((splits rest).map ((fun q : Int × List (Int × α) × List (Int × α) =>
        if q.2.1 = [] then g q.1 q.2.2 else 0) ∘ fun q =>
        (q.1, (d, x) :: q.2.1, q.2.2))) = 0 := by
      rw [listSum_congr (g := fun _ => (0 : W)) (fun q _ => by simp), listSum_zero]
    rw [h1, zero_add]
    have h2 := splits_first rest (fun e r => g (e + d * listDeg ([] : List (Int × α))) ((d, x) :: r))
    simp only [listDeg, mul_zero, add_zero] at h2
    rw [← h2]
    apply listSum_congr
    intro q _
    by_cases hq : q.2.1 = []
    · simp [hq, listDeg]
    · simp [hq]

theorem listSum_K_mul {α : Type} (c : K) (f : α → K) :
    ∀ l : List α, listSum (l.map fun q => c * f q) = c * listSum (l.map f)
  | [] => by simp [listSum]
  | a :: l => by simp only [List.map_cons, listSum, listSum_K_mul c f l, mul_add]


/-- Guard for the cyclic form. -/
def GZ (GV : Grading K V) (bs : List (List (Int × V))) : Prop :=
  (∀ b ∈ bs, b ≠ []) ∧ AllHomog GV bs.flatten

open Classical in
/-- The graded symmetric pairing on block lists. -/
noncomputable def PsiZ (CW : CyclicLInfAlg K W GW) (GV : Grading K V) (F : List (Int × V) → W) :
    List (List (Int × V)) → K
  | [] => 0
  | b0 :: rest => if rest ≠ [] ∧ GZ GV (b0 :: rest) then
      sgn K (listDeg b0 * listDeg rest.flatten) *
        CW.omega (CW.alg.b (rest.map fun blk => (listDeg blk, F blk))) (F b0) else 0

theorem GZ_blocks {bs : List (List (Int × V))} (h : GZ GV bs) :
    ∀ blk ∈ bs, blk ≠ [] ∧ AllHomog GV blk :=
  fun blk hb => ⟨h.1 blk hb, allHomog_sub GV h.2 (fun _ hy => List.mem_flatten.mpr ⟨blk, hb, hy⟩)⟩

theorem GZ_iff {bs cs : List (List (Int × V))} (hp : bs.flatten.Perm cs.flatten)
    (hm : (∀ b ∈ bs, b ≠ []) ↔ (∀ b ∈ cs, b ≠ [])) : GZ GV bs ↔ GZ GV cs := by
  unfold GZ
  rw [hm]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, allHomog_perm GV hp b⟩
  · rintro ⟨a, b⟩; exact ⟨a, allHomog_perm GV hp.symm b⟩

theorem om_smul_left' (CW : CyclicLInfAlg K W GW) (c : K) (x y : W) :
    CW.omega (c • x) y = c * CW.omega x y := CW.isCyclic.smul_left c x y

end X291H

section Lin
variable {K W V : Type} [CommRing K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {GW : Grading K W} {GV : Grading K V}
  (CW : CyclicLInfAlg K W GW) (dV : CochainDiff K V GV) (sdr : CyclicSDR K W V CW dV)

theorem X291H.Fm_hom' (blk : List (Int × V)) (hne : blk ≠ []) (hb : AllHomog GV blk) :
    GW.isHomog (listDeg blk) (X291H.Fm CW.alg sdr.i sdr.h blk) :=
  X291H.Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog blk.length blk le_rfl hb hne

theorem X291H.single_none (t : List (Int × Option V)) (h1 : t.countP X291H.nn = 1)
    (h2 : ¬ 2 ≤ t.length) : ∃ d, t = [(d, none)] := by
  rcases t with _ | ⟨⟨d, o⟩, _ | ⟨y, r⟩⟩
  · simp at h1
  · cases o with
    | none => exact ⟨d, rfl⟩
    | some v => simp [X291H.nn] at h1
  · simp at h2

theorem X291H.Fm_lin (c : K) (x y : V) : ∀ n : ℕ, ∀ t : List (Int × Option V), t.length ≤ n →
    t.countP X291H.nn = 1 → AllHomog GV (X291H.sub x t) → AllHomog GV (X291H.sub y t) →
    X291H.Fm CW.alg sdr.i sdr.h (X291H.sub (c • x + y) t) =
      c • X291H.Fm CW.alg sdr.i sdr.h (X291H.sub x t) + X291H.Fm CW.alg sdr.i sdr.h (X291H.sub y t) := by
  intro n
  induction n with
  | zero => intro t hl h1; rw [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)] at h1; simp at h1
  | succ n ih =>
    intro t hl h1 hx hy
    by_cases h2 : 2 ≤ t.length
    · have hl2 : ∀ z : V, 2 ≤ (X291H.sub z t).length := fun z => by simpa [X291H.sub] using h2
      rw [X291H.Fm_ge2 _ _ _ _ (hl2 _), X291H.Fm_ge2 _ _ _ _ (hl2 _), X291H.Fm_ge2 _ _ _ _ (hl2 _)]
      rw [X291H.phiS_lin CW.alg _ c x y t h1 hx hy
        (fun blk hb hb1 hxb hyb => ih blk (by omega) hb1 hxb hyb)
        (fun blk hne hb => X291H.Fm_hom' CW dV sdr blk hne hb)]
      rw [sdr.h_add, sdr.h_smul, neg_add, smul_neg]
    · obtain ⟨d, rfl⟩ := X291H.single_none t h1 h2
      simp only [X291H.sub, List.map_cons, List.map_nil, Option.getD_none, X291H.Fm_one]
      rw [sdr.i_add, sdr.i_smul]

theorem X291H.bV_lin (c : K) (x y : V) (t : List (Int × Option V))
    (h1 : t.countP X291H.nn = 1) (hx : AllHomog GV (X291H.sub x t))
    (hy : AllHomog GV (X291H.sub y t)) :
    X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (X291H.sub (c • x + y) t) =
      c • X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (X291H.sub x t) +
        X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (X291H.sub y t) := by
  by_cases h2 : 2 ≤ t.length
  · have hl2 : ∀ z : V, 2 ≤ (X291H.sub z t).length := fun z => by simpa [X291H.sub] using h2
    simp only [X291H.bV, if_pos (hl2 _)]
    rw [X291H.phiS_lin CW.alg _ c x y t h1 hx hy
        (fun blk hb hb1 hxb hyb => X291H.Fm_lin CW dV sdr c x y blk.length blk le_rfl hb1 hxb hyb)
        (fun blk hne hb => X291H.Fm_hom' CW dV sdr blk hne hb)]
    rw [sdr.p_add, sdr.p_smul]
  · obtain ⟨d, rfl⟩ := X291H.single_none t h1 h2
    simp only [X291H.sub, List.map_cons, List.map_nil, Option.getD_none, X291H.bV]
    simp [listSum, dV.d_add, dV.d_smul]

theorem X291H.templ (pre post : List (Int × V)) (d : Int) (z : V) :
    X291H.sub z (pre.map (fun q => (q.1, some q.2)) ++ (d, none) :: post.map (fun q => (q.1, some q.2)))
      = pre ++ (d, z) :: post := by
  simp [X291H.sub, List.map_map, Function.comp_def]

theorem X291H.templ_count (pre post : List (Int × V)) (d : Int) :
    (pre.map (fun q => (q.1, some q.2)) ++ (d, none) :: post.map (fun q => (q.1, some q.2))).countP
      X291H.nn = 1 := by
  have h0 : ∀ l : List (Int × V), (l.map (fun q => (q.1, some q.2))).countP X291H.nn = 0 := by
    intro l
    rw [List.countP_eq_zero]
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha
    simp [X291H.nn]
  rw [List.countP_append, List.countP_cons, h0, h0]
  simp [X291H.nn]

theorem X291H.allHomog_mid (pre post : List (Int × V)) (d : Int) (z : V)
    (h1 : AllHomog GV pre) (h2 : GV.isHomog d z) (h3 : AllHomog GV post) :
    AllHomog GV (pre ++ (d, z) :: post) := by
  rw [X291H.allHomog_iff] at h1 h3 ⊢
  intro r hr
  simp only [List.mem_append, List.mem_cons] at hr
  rcases hr with hr | rfl | hr
  · exact h1 r hr
  · exact h2
  · exact h3 r hr

end Lin

theorem X291H.zero_of_dbl {M : Type} [AddCommGroup M] {a : M} (h : a = a + a) : a = 0 := by
  have : a + a = a + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

section Hard
variable {K W V : Type} [CommRing K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {GW : Grading K W} {GV : Grading K V}
  (CW : CyclicLInfAlg K W GW) (dV : CochainDiff K V GV) (sdr : CyclicSDR K W V CW dV)

theorem X291H.Fm_add : ∀ pre d x y post,
    AllHomog GV pre → GV.isHomog d x → GV.isHomog d y → AllHomog GV post →
    X291H.Fm CW.alg sdr.i sdr.h (pre ++ (d, x + y) :: post) =
      X291H.Fm CW.alg sdr.i sdr.h (pre ++ (d, x) :: post) +
        X291H.Fm CW.alg sdr.i sdr.h (pre ++ (d, y) :: post) := by
  intro pre d x y post hpre hx hy hpost
  have := X291H.Fm_lin CW dV sdr 1 x y _ _ le_rfl (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d x hpre hx hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d y hpre hy hpost)
  rw [X291H.templ, X291H.templ, X291H.templ, one_smul, one_smul] at this
  exact this
theorem X291H.Fm_smul : ∀ pre d (c : K) x post,
    AllHomog GV pre → GV.isHomog d x → AllHomog GV post →
    X291H.Fm CW.alg sdr.i sdr.h (pre ++ (d, c • x) :: post) =
      c • X291H.Fm CW.alg sdr.i sdr.h (pre ++ (d, x) :: post) := by
  intro pre d c x post hpre hx hpost
  have h0 := GV.homog_zero d
  have hz := X291H.Fm_lin CW dV sdr 1 0 0 _ _ le_rfl (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
  simp only [X291H.templ, one_smul, add_zero] at hz
  have := X291H.Fm_lin CW dV sdr c x 0 _ _ le_rfl (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d x hpre hx hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
  rw [X291H.templ, X291H.templ, X291H.templ, add_zero] at this
  have hz0 := X291H.zero_of_dbl hz
  rw [this, hz0, add_zero]
theorem X291H.allHomog_two {pre post : List (Int × V)} {dx dy : Int} {x y : V}
    (hpre : AllHomog GV pre) (hx : GV.isHomog dx x) (hy : GV.isHomog dy y)
    (hpost : AllHomog GV post) : AllHomog GV (pre ++ (dx, x) :: (dy, y) :: post) := by
  rw [X291H.allHomog_iff] at hpre hpost ⊢
  intro r hr
  simp only [List.mem_append, List.mem_cons] at hr
  rcases hr with hr | rfl | rfl | hr
  · exact hpre r hr
  · exact hx
  · exact hy
  · exact hpost r hr

theorem X291H.phiS_swap (n : ℕ)
    (ih : ∀ P dx x dy y Q, (P ++ (dx, x) :: (dy, y) :: Q).length < n →
      AllHomog GV (P ++ (dx, x) :: (dy, y) :: Q) →
      X291H.Fm CW.alg sdr.i sdr.h (P ++ (dy, y) :: (dx, x) :: Q) =
        sgn K (dx * dy) • X291H.Fm CW.alg sdr.i sdr.h (P ++ (dx, x) :: (dy, y) :: Q))
    (P : List (Int × V)) (dx : Int) (x : V) (dy : Int) (y : V) (Q : List (Int × V))
    (hl : (P ++ (dx, x) :: (dy, y) :: Q).length ≤ n)
    (hh : AllHomog GV (P ++ (dx, x) :: (dy, y) :: Q)) :
    X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) (P ++ (dy, y) :: (dx, x) :: Q) =
      sgn K (dx * dy) • X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h)
        (P ++ (dx, x) :: (dy, y) :: Q) := by
  have hp := X291H.perm_swap_mid P Q (dx, x) (dy, y)
  rw [X291H.phiS_eq_SS CW.alg _ n _ (X291H.allHomog_perm GV hp.symm hh) (by rw [hp.length_eq]; exact hl),
    X291H.phiS_eq_SS CW.alg _ n _ hh hl]
  exact X291H.SS_swap P _ (X291H.PsiG_sym CW.alg _ n
    (fun blk hne hb => X291H.Fm_hom' CW dV sdr blk hne hb) ih) dx x dy y Q

theorem X291H.Fm_symm_aux : ∀ n : ℕ, ∀ P dx x dy y Q, (P ++ (dx, x) :: (dy, y) :: Q).length < n →
    AllHomog GV (P ++ (dx, x) :: (dy, y) :: Q) →
    X291H.Fm CW.alg sdr.i sdr.h (P ++ (dy, y) :: (dx, x) :: Q) =
      sgn K (dx * dy) • X291H.Fm CW.alg sdr.i sdr.h (P ++ (dx, x) :: (dy, y) :: Q) := by
  intro n
  induction n with
  | zero => intro P dx x dy y Q hl; omega
  | succ n ih =>
    intro P dx x dy y Q hl hh
    have h2 : ∀ (a b : Int × V), 2 ≤ (P ++ a :: b :: Q).length := fun a b => by simp; omega
    rw [X291H.Fm_ge2 _ _ _ _ (h2 _ _), X291H.Fm_ge2 _ _ _ _ (h2 _ _),
      X291H.phiS_swap CW dV sdr n ih P dx x dy y Q (by omega) hh, sdr.h_smul, smul_neg]

theorem X291H.Fm_symm : ∀ pre dx x dy y post,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y → AllHomog GV post →
    X291H.Fm CW.alg sdr.i sdr.h (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • X291H.Fm CW.alg sdr.i sdr.h (pre ++ (dx, x) :: (dy, y) :: post) := by
  intro pre dx x dy y post hpre hx hy hpost
  exact X291H.Fm_symm_aux CW dV sdr _ pre dx x dy y post (Nat.lt_succ_self _)
    (X291H.allHomog_two hpre hx hy hpost)
theorem X291H.bV_add : ∀ pre d x y post,
    AllHomog GV pre → GV.isHomog d x → GV.isHomog d y → AllHomog GV post →
    X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (d, x + y) :: post) =
      X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (d, x) :: post) +
        X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (d, y) :: post) := by
  intro pre d x y post hpre hx hy hpost
  have := X291H.bV_lin CW dV sdr 1 x y _ (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d x hpre hx hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d y hpre hy hpost)
  rw [X291H.templ, X291H.templ, X291H.templ, one_smul, one_smul] at this
  exact this
theorem X291H.bV_smul : ∀ pre d (c : K) x post,
    AllHomog GV pre → GV.isHomog d x → AllHomog GV post →
    X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (d, c • x) :: post) =
      c • X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (d, x) :: post) := by
  intro pre d c x post hpre hx hpost
  have h0 := GV.homog_zero d
  have hz := X291H.bV_lin CW dV sdr 1 0 0 _ (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
  simp only [X291H.templ, one_smul, add_zero] at hz
  have := X291H.bV_lin CW dV sdr c x 0 _ (X291H.templ_count pre post d)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d x hpre hx hpost)
    (by rw [X291H.templ]; exact X291H.allHomog_mid pre post d 0 hpre h0 hpost)
  rw [X291H.templ, X291H.templ, X291H.templ, add_zero] at this
  have hz0 := X291H.zero_of_dbl hz
  rw [this, hz0, add_zero]
theorem X291H.bV_symm : ∀ pre dx x dy y post,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y → AllHomog GV post →
    X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) •
        X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ (dx, x) :: (dy, y) :: post) := by
  intro pre dx x dy y post hpre hx hy hpost
  have hh := X291H.allHomog_two hpre hx hy hpost
  have h2 : ∀ (a b : Int × V), 2 ≤ (pre ++ a :: b :: post).length := fun a b => by simp; omega
  simp only [X291H.bV, if_pos (h2 _ _)]
  rw [X291H.phiS_swap CW dV sdr _ (fun P dx x dy y Q hl hh =>
      X291H.Fm_symm_aux CW dV sdr _ P dx x dy y Q hl hh) pre dx x dy y post le_rfl hh, sdr.p_smul]
theorem X291H.bV_homog : ∀ xs, AllHomog GV xs → xs ≠ [] →
    GV.isHomog (listDeg xs + 1) (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d xs) := by
  intro xs hxs hne
  unfold X291H.bV
  split_ifs with h2
  · apply sdr.p_homog
    exact X291H.phiS_homog CW.alg _ xs hxs (fun blk hb hlt hsub =>
      X291H.Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog blk.length blk le_rfl
        (X291H.allHomog_sub GV hxs hsub) hb)
  · obtain ⟨⟨d, v⟩, rfl⟩ : ∃ x, xs = [x] := by
      rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact absurd rfl hne
      · exact ⟨x, rfl⟩
      · simp at h2
    simpa [listSum, listDeg] using dV.d_homog d v hxs.1

theorem X291H.bV_homog' (l : List (Int × V)) (hl : AllHomog GV l) :
    GV.isHomog (listDeg l + 1) (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l) := by
  by_cases h : l = []
  · subst h
    have : X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d [] = 0 := by simp [X291H.bV, listSum]
    rw [this]; exact GV.homog_zero _
  · exact X291H.bV_homog CW dV sdr l hl h

theorem X291H.listSum_map_hom {M N : Type} [AddCommGroup M] [AddCommGroup N] (φ : M → N)
    (h0 : φ 0 = 0) (hadd : ∀ a b, φ (a + b) = φ a + φ b) {α : Type} (f : α → M) :
    ∀ L : List α, φ (listSum (L.map f)) = listSum (L.map fun q => φ (f q))
  | [] => by simp [listSum, h0]
  | q :: L => by simp only [List.map_cons, listSum, hadd, X291H.listSum_map_hom φ h0 hadd f L]

theorem X291H.phiS_single (x : Int × V) :
    X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) [x] = 0 := by
  simp [X291H.phiS, partitions, insertIntoBlocks, listSum]

theorem X291H.b_neg (e : Int) (w : W) (T : List (Int × W)) (hw : GW.isHomog e w)
    (hT : AllHomog GW T) : CW.alg.b ((e, -w) :: T) = -CW.alg.b ((e, w) :: T) := by
  have := CW.alg.b_smul [] e (-1) w T trivial hw hT
  simpa using this

theorem X291H.h_zero : sdr.h 0 = 0 := by simpa using sdr.h_smul 0 0

theorem X291H.p_zero : sdr.p 0 = 0 := by simpa using sdr.p_smul 0 0

theorem X291H.key_inst (xs : List (Int × V)) (hx : AllHomog GV xs) (hne : xs ≠ [])
    (IH : ∀ U : List (Int × V), U.length < xs.length → AllHomog GV U → U ≠ [] →
      X291H.Efull (K := K) CW.alg (X291H.Fm CW.alg sdr.i sdr.h) U =
        X291H.RrS (K := K) (X291H.Fm CW.alg sdr.i sdr.h) (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d) U) :
    listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else
      sgn K q.1 • X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h)
        ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) =
    -CW.alg.b [(listDeg xs + 1, X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs)] := by
  have hK := X291H.key CW.alg (X291H.Fm CW.alg sdr.i sdr.h) (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d)
    (fun blk hb hh => X291H.Fm_hom' CW dV sdr blk hb hh) (X291H.bV_homog' CW dV sdr) xs hx hne IH
  exact (neg_eq_of_add_eq_zero_right hK).symm

theorem X291H.morph_all : ∀ n : ℕ, ∀ xs : List (Int × V), xs.length ≤ n → AllHomog GV xs →
    xs ≠ [] →
    X291H.Efull (K := K) CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs =
      X291H.RrS (K := K) (X291H.Fm CW.alg sdr.i sdr.h) (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d) xs := by
  intro n
  induction n with
  | zero => intro xs hl _ hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro xs hl hx hne
    have hk := X291H.key_inst CW dV sdr xs hx hne (fun U hU hUh hUne => ih U (by omega) hUh hUne)
    by_cases h2 : 2 ≤ xs.length
    · have hΦ : GW.isHomog (listDeg xs + 1) (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs) :=
        X291H.phiS_homog CW.alg _ xs hx (fun blk hb _ hs =>
          X291H.Fm_hom' CW dV sdr blk hb (X291H.allHomog_sub GV hx hs))
      have hhom := sdr.homotopy _ _ hΦ
      rw [show listDeg xs + 1 - 1 = listDeg xs by ring] at hhom
      rw [X291H.E_split CW.alg _ xs hne, X291H.Fm_ge2 _ _ _ xs h2]
      unfold X291H.RrS
      have hterm : ∀ q ∈ splits xs, (if q.2.1 = [] then 0 else sgn K q.1 •
          X291H.Fm CW.alg sdr.i sdr.h ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) =
          (if q.2.2 = [] then (if q.2.1 = [] then 0 else
            sgn K q.1 • sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1)) else 0) +
          (fun w => sdr.h (-w)) (if q.2.1 = [] then 0 else sgn K q.1 • X291H.phiS CW.alg
            (X291H.Fm CW.alg sdr.i sdr.h)
            ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) := by
        intro q _
        by_cases hl0 : q.2.1 = []
        · simp [hl0, X291H.h_zero CW dV sdr]
        · by_cases hr0 : q.2.2 = []
          · rw [hr0]
            simp [hl0, X291H.Fm_one, X291H.phiS_single CW dV sdr, X291H.h_zero CW dV sdr]
          · have hlen : 2 ≤ ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) ::
                q.2.2).length := by
              have : 0 < q.2.2.length := List.length_pos_iff.mpr hr0
              simp; omega
            simp only [if_neg hl0, if_neg hr0, zero_add]
            rw [X291H.Fm_ge2 _ _ _ _ hlen, X291H.h_neg sdr, sdr.h_smul, smul_neg]
      rw [listSum_congr hterm, X291H.listSum_add,
        X291H.splits_last xs (fun e l => if l = [] then 0 else
          sgn K e • sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l))]
      rw [← X291H.listSum_map_hom (fun w => sdr.h (-w)) (by simp [X291H.h_zero CW dV sdr])
        (fun a b => by simp only [neg_add, sdr.h_add])]
      rw [hk, if_neg hne, X291H.sgn_zero, one_smul]
      simp only [neg_neg]
      rw [X291H.b_neg CW _ _ [] (sdr.h_homog _ _ hΦ |> fun h => by simpa using h) trivial]
      have hb : X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d xs =
          sdr.p (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs) := by
        simp [X291H.bV, h2]
      rw [hb]
      have : CW.alg.b [(listDeg xs, sdr.h (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs))] =
          X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs -
          sdr.i (sdr.p (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs)) -
          sdr.h (CW.alg.b [(listDeg xs + 1, X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs)]) := by
        rw [← hhom]; abel
      rw [this]; abel
    · obtain ⟨⟨d, v⟩, rfl⟩ : ∃ x, xs = [x] := by
        rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
        · exact absurd rfl hne
        · exact ⟨x, rfl⟩
        · simp at h2
      rw [X291H.E_split CW.alg _ _ hne, X291H.phiS_single CW dV sdr, X291H.Fm_one]
      simp [X291H.RrS, splits, listSum, listDeg, X291H.sgn_zero, X291H.Fm_one, X291H.bV]
      exact sdr.i_cochain d v hx.1

theorem X291H.Fm_morph : ∀ xs, AllHomog GV xs → xs ≠ [] →
    listSum ((partitions xs).map fun (e, bs) =>
      sgn K e • CW.alg.b (bs.map fun blk => (listDeg blk, X291H.Fm CW.alg sdr.i sdr.h blk))) =
    listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : W)
      else sgn K e • X291H.Fm CW.alg sdr.i sdr.h
        ((listDeg l + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l) :: r)) := by
  intro xs hx hne
  have h := X291H.morph_all CW dV sdr xs.length xs le_rfl hx hne
  have eR : X291H.RrS (K := K) (X291H.Fm CW.alg sdr.i sdr.h)
      (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d) xs =
      listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : W)
      else sgn K e • X291H.Fm CW.alg sdr.i sdr.h
        ((listDeg l + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l) :: r)) := by
    unfold X291H.RrS
    apply X291H.listSum_congr
    intro q _
    rcases q with ⟨e, l, r⟩
    cases l <;> simp
  rw [← eR, ← h]
  rfl
theorem X291H.bV_jacobi : ∀ xs, AllHomog GV xs → xs ≠ [] →
    listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : V)
      else sgn K e • X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d
        ((listDeg l + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l) :: r)) = 0 := by
  intro xs hx hne
  have eR : listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : V)
      else sgn K e • X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d
        ((listDeg l + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l) :: r)) =
      listSum ((splits xs).map fun q => if q.2.1 = [] then 0 else sgn K q.1 •
        X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d
          ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) := by
    apply X291H.listSum_congr
    intro q _
    rcases q with ⟨e, l, r⟩
    cases l <;> simp
  rw [eR]
  have hpneg : ∀ w : W, sdr.p (-w) = -sdr.p w := fun w => by simpa using sdr.p_smul (-1) w
  by_cases h2 : 2 ≤ xs.length
  · have hk := X291H.key_inst CW dV sdr xs hx hne
      (fun U _ hU hUne => X291H.morph_all CW dV sdr U.length U le_rfl hU hUne)
    have hΦ : GW.isHomog (listDeg xs + 1) (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs) :=
      X291H.phiS_homog CW.alg _ xs hx (fun blk hb _ hs =>
        X291H.Fm_hom' CW dV sdr blk hb (X291H.allHomog_sub GV hx hs))
    have hterm : ∀ q ∈ splits xs, (if q.2.1 = [] then 0 else sgn K q.1 •
        X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d
          ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) =
        (if q.2.2 = [] then (if q.2.1 = [] then 0 else
          sgn K q.1 • dV.d (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1)) else 0) +
        sdr.p (if q.2.1 = [] then 0 else sgn K q.1 • X291H.phiS CW.alg
          (X291H.Fm CW.alg sdr.i sdr.h)
          ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) :: q.2.2)) := by
      intro q _
      by_cases hl0 : q.2.1 = []
      · simp [hl0, X291H.p_zero CW dV sdr]
      · by_cases hr0 : q.2.2 = []
        · rw [hr0]
          simp [hl0, X291H.phiS_single CW dV sdr, X291H.p_zero CW dV sdr, X291H.bV, listSum]
        · have hlen : 2 ≤ ((listDeg q.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.1) ::
              q.2.2).length := by
            have : 0 < q.2.2.length := List.length_pos_iff.mpr hr0
            simp; omega
          simp only [if_neg hl0, if_neg hr0, zero_add]
          rw [sdr.p_smul]
          conv_lhs => rw [X291H.bV, if_pos hlen]
    rw [X291H.listSum_congr hterm, X291H.listSum_add,
      X291H.splits_last xs (fun e l => if l = [] then 0 else
        sgn K e • dV.d (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l))]
    rw [← X291H.listSum_map_hom sdr.p (X291H.p_zero CW dV sdr) sdr.p_add]
    rw [hk, if_neg hne, X291H.sgn_zero, one_smul, hpneg]
    have hb : X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d xs =
        sdr.p (X291H.phiS CW.alg (X291H.Fm CW.alg sdr.i sdr.h) xs) := by
      simp [X291H.bV, h2]
    rw [hb, sdr.p_cochain _ _ hΦ]
    abel
  · obtain ⟨⟨d, v⟩, rfl⟩ : ∃ x, xs = [x] := by
      rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact absurd rfl hne
      · exact ⟨x, rfl⟩
      · simp at h2
    simp [splits, listSum, listDeg, X291H.sgn_zero, X291H.bV, dV.d_sq]
theorem X291H.PsiZ_sym : X291H.SymP (K := K) (W := K)
    (X291H.PsiZ CW GV (X291H.Fm CW.alg sdr.i sdr.h)) := by
  have hFh := fun blk hb hh => X291H.Fm_hom' CW dV sdr blk hb hh
  have hFs := fun P dx x dy y Q (hh : AllHomog GV (P ++ (dx, x) :: (dy, y) :: Q)) =>
    X291H.Fm_symm_aux CW dV sdr _ P dx x dy y Q (Nat.lt_succ_self _) hh
  have mapH : ∀ L : List (List (Int × V)), (∀ blk ∈ L, blk ≠ [] ∧ AllHomog GV blk) →
      AllHomog GW (L.map fun blk => (listDeg blk, X291H.Fm CW.alg sdr.i sdr.h blk)) :=
    fun L hL => X291H.mapped_homog _ L (fun blk hb => hFh blk (hL blk hb).1 (hL blk hb).2)
  constructor
  · intro B b1 b2 C
    have hp : (B ++ b2 :: b1 :: C).flatten.Perm (B ++ b1 :: b2 :: C).flatten := by
      simp only [List.flatten_append, List.flatten_cons]
      exact List.Perm.append_left _ (by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm)
    have hm : (∀ b ∈ B ++ b2 :: b1 :: C, b ≠ []) ↔ (∀ b ∈ B ++ b1 :: b2 :: C, b ≠ []) := by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · intro h b hb; apply h; tauto
      · intro h b hb; apply h; tauto
    have hg := X291H.GZ_iff (GV := GV) hp hm
    rcases B with _ | ⟨b0, B⟩
    · simp only [List.nil_append] at hg ⊢
      simp only [X291H.PsiZ]
      by_cases hG : X291H.GZ GV (b1 :: b2 :: C)
      · rw [if_pos ⟨by simp, hg.mpr hG⟩, if_pos ⟨by simp, hG⟩]
        have hb := X291H.GZ_blocks hG
        have h1 := hb b1 (by simp)
        have h2 := hb b2 (by simp)
        have hC := mapH C (fun blk hm => hb blk (by simp [hm]))
        have hF1 := hFh b1 h1.1 h1.2
        have hF2 := hFh b2 h2.1 h2.2
        have e1 := X291H.b_move CW.alg _ _ hF1 _ [] trivial hC
        have e2 := X291H.b_move CW.alg _ _ hF2 _ [] trivial hC
        simp only [List.nil_append] at e1 e2
        simp only [List.map_cons, List.flatten_cons, X291H.listDeg_append]
        rw [e1, e2, X291H.om_smul_left', X291H.om_smul_left',
          CW.isCyclic.cyclic _ _ _ _ _ hC hF1 hF2, X291H.listDeg_blocks]
        rcases X291H.sgn_pm (K := K) (listDeg b1 * listDeg b2) with s1 | s1 <;>
        rcases X291H.sgn_pm (K := K) (listDeg b1 * listDeg C.flatten) with s2 | s2 <;>
        rcases X291H.sgn_pm (K := K) (listDeg b2 * listDeg C.flatten) with s3 | s3 <;>
        simp only [mul_add, X291H.sgn_add, mul_comm (listDeg b2) (listDeg b1), s1, s2, s3] <;> ring
      · rw [if_neg (fun h => hG (hg.mp h.2)), if_neg (fun h => hG h.2), smul_zero]
    · simp only [List.cons_append] at hg ⊢
      simp only [X291H.PsiZ]
      by_cases hG : X291H.GZ GV (b0 :: (B ++ b1 :: b2 :: C))
      · rw [if_pos ⟨by simp, hg.mpr hG⟩, if_pos ⟨by simp, hG⟩]
        have hb := X291H.GZ_blocks hG
        have hpr : (B ++ b2 :: b1 :: C).flatten.Perm (B ++ b1 :: b2 :: C).flatten := by
          exact (List.perm_append_left_iff b0).mp (by simpa using hp)
        rw [X291H.listDeg_perm hpr]
        simp only [List.map_append, List.map_cons]
        rw [CW.alg.b_symm _ _ _ _ _ _ (mapH B (fun blk hm => hb blk (by simp [hm])))
          (hFh b1 (hb b1 (by simp)).1 (hb b1 (by simp)).2)
          (hFh b2 (hb b2 (by simp)).1 (hb b2 (by simp)).2)
          (mapH C (fun blk hm => hb blk (by simp [hm])))]
        rw [X291H.om_smul_left']
        ring
      · rw [if_neg (fun h => hG (hg.mp h.2)), if_neg (fun h => hG h.2), smul_zero]
  · intro B P dx x dy y Q C
    have hpb : (P ++ (dy, y) :: (dx, x) :: Q).Perm (P ++ (dx, x) :: (dy, y) :: Q) :=
      X291H.perm_swap_mid P Q _ _
    have hp : (B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C).flatten.Perm
        (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C).flatten := by
      simp only [List.flatten_append, List.flatten_cons]
      exact List.Perm.append_left _ (List.Perm.append_right _ hpb)
    have hm : (∀ b ∈ B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C, b ≠ []) ↔
        (∀ b ∈ B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C, b ≠ []) := by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · intro h b hb
        rcases hb with hb | rfl | hb
        · exact h b (Or.inl hb)
        · simp
        · exact h b (Or.inr (Or.inr hb))
      · intro h b hb
        rcases hb with hb | rfl | hb
        · exact h b (Or.inl hb)
        · simp
        · exact h b (Or.inr (Or.inr hb))
    have hg := X291H.GZ_iff (GV := GV) hp hm
    rcases B with _ | ⟨b0, B⟩
    · simp only [List.nil_append] at hg ⊢
      simp only [X291H.PsiZ]
      by_cases hc : C ≠ [] ∧ X291H.GZ GV ((P ++ (dx, x) :: (dy, y) :: Q) :: C)
      · rw [if_pos ⟨hc.1, hg.mpr hc.2⟩, if_pos hc]
        have hb := X291H.GZ_blocks hc.2
        have hbb := hb (P ++ (dx, x) :: (dy, y) :: Q) (by simp)
        rw [X291H.listDeg_perm hpb, hFs P dx x dy y Q hbb.2, CW.isCyclic.smul_right]
        ring
      · rw [if_neg (fun h => hc ⟨h.1, hg.mp h.2⟩), if_neg hc, smul_zero]
    · simp only [List.cons_append] at hg ⊢
      simp only [X291H.PsiZ]
      by_cases hc : X291H.GZ GV (b0 :: (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C))
      · rw [if_pos ⟨by simp, hg.mpr hc⟩, if_pos ⟨by simp, hc⟩]
        have hb := X291H.GZ_blocks hc
        have hbb := hb (P ++ (dx, x) :: (dy, y) :: Q) (by simp)
        have hpr : (B ++ (P ++ (dy, y) :: (dx, x) :: Q) :: C).flatten.Perm
            (B ++ (P ++ (dx, x) :: (dy, y) :: Q) :: C).flatten := by
          exact (List.perm_append_left_iff b0).mp (by simpa using hp)
        rw [X291H.listDeg_perm hpr]
        simp only [List.map_append, List.map_cons]
        rw [X291H.listDeg_perm hpb, hFs P dx x dy y Q hbb.2,
          CW.alg.b_smul _ _ _ _ _ (mapH B (fun blk hm => hb blk (by simp [hm])))
            (hFh _ hbb.1 hbb.2) (mapH C (fun blk hm => hb blk (by simp [hm]))),
          X291H.om_smul_left']
        ring
      · rw [if_neg (fun h => hc (hg.mp h.2)), if_neg (fun h => hc h.2), smul_zero]

theorem X291H.om_listSum_left {α : Type} (c : α → K) (w : α → W) (z : W) :
    ∀ L : List α, CW.omega (listSum (L.map fun q => c q • w q)) z =
      listSum (L.map fun q => c q * CW.omega (w q) z)
  | [] => by simp [listSum, X291H.omega_zero_left K W CW.alg CW.omega CW.isCyclic]
  | q :: L => by
    simp only [List.map_cons, listSum, CW.isCyclic.add_left, CW.isCyclic.smul_left,
      X291H.om_listSum_left c w z L]

theorem X291H.Z_front (zs : List (Int × V)) (hz : AllHomog GV zs) (hne : zs ≠ []) (dy : Int) (y : V)
    (hy : GV.isHomog dy y) :
    X291H.SS (K := K) (X291H.PsiZ CW GV (X291H.Fm CW.alg sdr.i sdr.h)) ((dy, y) :: zs) =
      sgn K (dy * listDeg zs) *
        CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d zs)) (sdr.i y) := by
  rw [X291H.C4 dy y zs _ (X291H.PsiZ_sym CW dV sdr).1]
  have per : ∀ q ∈ splits zs, sgn K q.1 • X291H.SS (K := K) (fun τ =>
      X291H.PsiZ CW GV (X291H.Fm CW.alg sdr.i sdr.h) (((dy, y) :: q.2.1) :: τ)) q.2.2 =
      if q.2.1 = [] then sgn K q.1 * (sgn K (dy * listDeg q.2.2) *
        CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d q.2.2)) (sdr.i y)) else 0 := by
    intro q hq
    obtain ⟨hm, hR⟩ := X291H.split_homog hz hq
    by_cases hR0 : q.2.2 = []
    · have hm0 : q.2.1 ≠ [] := by
        intro h
        have := X291H.split_len hq
        rw [h, hR0] at this
        simp at this
        exact hne (List.eq_nil_of_length_eq_zero this.symm)
      rw [hR0, X291H.SS_nil, if_neg hm0]
      simp [X291H.PsiZ]
    · have hY : AllHomog GV ((dy, y) :: q.2.1) := ⟨hy, hm⟩
      have hFY := X291H.Fm_hom' CW dV sdr ((dy, y) :: q.2.1) (by simp) hY
      rw [X291H.SS_congr (Ψ2 := fun τ => sgn K (listDeg ((dy, y) :: q.2.1) * listDeg q.2.2) *
          CW.omega (CW.alg.b (τ.map fun blk => (listDeg blk, X291H.Fm CW.alg sdr.i sdr.h blk)))
            (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1)))]
      · have e1 := X291H.SS_smul (K := K) (W := K) (fun τ : List (List (Int × V)) =>
          CW.omega (CW.alg.b (τ.map fun blk => (listDeg blk, X291H.Fm CW.alg sdr.i sdr.h blk)))
            (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1))) (sgn K (listDeg ((dy, y) :: q.2.1) *
              listDeg q.2.2)) q.2.2
        simp only [smul_eq_mul] at e1
        rw [e1]
        have e2 : X291H.SS (K := K) (fun τ : List (List (Int × V)) =>
            CW.omega (CW.alg.b (τ.map fun blk => (listDeg blk, X291H.Fm CW.alg sdr.i sdr.h blk)))
              (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1))) q.2.2 =
            CW.omega (X291H.Efull (K := K) CW.alg (X291H.Fm CW.alg sdr.i sdr.h) q.2.2)
              (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1)) := by
          unfold X291H.Efull X291H.SS
          rw [X291H.om_listSum_left CW]
          rfl
        rw [e2, X291H.morph_all CW dV sdr _ _ le_rfl hR hR0]
        unfold X291H.RrS
        have e3 : listSum ((splits q.2.2).map fun p => if p.2.1 = [] then 0 else
            sgn K p.1 • X291H.Fm CW.alg sdr.i sdr.h
              ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2)) =
            listSum ((splits q.2.2).map fun p => (if p.2.1 = [] then (0 : K) else sgn K p.1) •
              X291H.Fm CW.alg sdr.i sdr.h
              ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2)) := by
          apply X291H.listSum_congr; intro p _; split_ifs <;> simp
        rw [e3, X291H.om_listSum_left CW]
        by_cases hm0 : q.2.1 = []
        · rw [if_pos hm0]
          have e4 : ∀ p ∈ splits q.2.2, (if p.2.1 = [] then (0 : K) else sgn K p.1) *
              CW.omega (X291H.Fm CW.alg sdr.i sdr.h
                ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2))
                (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1)) =
              if p.2.2 = [] then (if p.2.1 = [] then (0 : K) else sgn K p.1) *
                CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1)) (sdr.i y) else 0 := by
            intro p hp
            obtain ⟨hl, hr⟩ := X291H.split_homog hR hp
            by_cases hr0 : p.2.2 = []
            · rw [if_pos hr0, hr0, hm0, X291H.Fm_one, X291H.Fm_one]
            · rw [if_neg hr0, X291H.cyc_morph sdr ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2)
                ((dy, y) :: q.2.1) ⟨X291H.bV_homog' CW dV sdr _ hl, hr⟩ hY
                (by simp) (by simp)]
              · simp
              · have : 0 < p.2.2.length := List.length_pos_iff.mpr hr0
                simp; omega
          rw [X291H.listSum_congr e4, X291H.splits_last q.2.2 (fun e l =>
            (if l = [] then (0 : K) else sgn K e) *
              CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d l)) (sdr.i y)),
            if_neg hR0, X291H.sgn_zero, hm0]
          simp [listDeg]
        · rw [if_neg hm0]
          have e4 : ∀ p ∈ splits q.2.2, (if p.2.1 = [] then (0 : K) else sgn K p.1) *
              CW.omega (X291H.Fm CW.alg sdr.i sdr.h
                ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2))
                (X291H.Fm CW.alg sdr.i sdr.h ((dy, y) :: q.2.1)) = 0 := by
            intro p hp
            obtain ⟨hl, hr⟩ := X291H.split_homog hR hp
            rw [X291H.cyc_morph sdr ((listDeg p.2.1 + 1, X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d p.2.1) :: p.2.2)
                ((dy, y) :: q.2.1) ⟨X291H.bV_homog' CW dV sdr _ hl, hr⟩ hY
                (by simp) (by simp)]
            · simp
            · have : 0 < q.2.1.length := List.length_pos_iff.mpr hm0
              simp; omega
          rw [X291H.listSum_congr e4, X291H.listSum_zero]
          simp
      · intro t ht
        obtain ⟨tp, tne⟩ := X291H.part_struct q.2.2 t ht
        have htne : t.2 ≠ [] := by
          intro h; rw [h] at tp; simp at tp
          first | exact hR0 tp | exact hR0 tp.symm
        simp only [X291H.PsiZ]
        rw [if_pos, X291H.part_deg ht]
        refine ⟨htne, ?_, ?_⟩
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp
          · exact tne b hb
        · rw [X291H.allHomog_iff]
          intro r hr'
          simp only [List.flatten_cons, List.mem_cons, List.mem_append] at hr'
          rw [X291H.allHomog_iff] at hm hR
          rcases hr' with (rfl | hr') | hr'
          · exact hy
          · exact hm r hr'
          · exact hR r (tp.subset hr')
  rw [X291H.listSum_congr per]
  have := X291H.splits_first zs (fun e R => sgn K e * (sgn K (dy * listDeg R) *
    CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d R)) (sdr.i y)))
  rw [this, X291H.sgn_zero, one_mul]

theorem X291H.Z_end (zs : List (Int × V)) (hz : AllHomog GV zs) (hne : zs ≠ []) (dy : Int) (y : V)
    (hy : GV.isHomog dy y) :
    CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d zs)) (sdr.i y) =
      X291H.SS (K := K) (X291H.PsiZ CW GV (X291H.Fm CW.alg sdr.i sdr.h)) (zs ++ [(dy, y)]) := by
  have h1 := X291H.Z_front CW dV sdr zs hz hne dy y hy
  have h2 := X291H.SS_move _ (X291H.PsiZ_sym CW dV sdr) dy y zs []
  simp only [List.nil_append, smul_eq_mul] at h2
  rw [h2] at h1
  have h3 := congrArg (fun t => sgn K (dy * listDeg zs) * t) h1
  simp only [← mul_assoc, X291H.sgn_mul_self, one_mul] at h3
  exact h3.symm

theorem X291H.bV_cyclic : ∀ pre dx x dy y,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y →
    CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ [(dx, x)]))) (sdr.i y) =
      sgn K (dx * dy) *
        CW.omega (sdr.i (X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d (pre ++ [(dy, y)]))) (sdr.i x) := by
  intro pre dx x dy y hpre hx hy
  have hzx : AllHomog GV (pre ++ [(dx, x)]) := X291H.allHomog_mid pre [] dx x hpre hx trivial
  have hzy : AllHomog GV (pre ++ [(dy, y)]) := X291H.allHomog_mid pre [] dy y hpre hy trivial
  rw [X291H.Z_end CW dV sdr _ hzx (by simp) dy y hy, X291H.Z_end CW dV sdr _ hzy (by simp) dx x hx]
  have := X291H.SS_swap pre _ (X291H.PsiZ_sym CW dV sdr) dy y dx x []
  simp only [List.append_assoc, List.singleton_append, smul_eq_mul] at this ⊢
  rw [this, mul_comm dy dx]

/-- The transferred L-infinity[1] structure. -/
def X291H.LVs : LInfAlg K V GV where
  b := X291H.bV CW.alg sdr.i sdr.p sdr.h dV.d
  b_nil := by simp [X291H.bV, listSum]
  b_homog := X291H.bV_homog CW dV sdr
  b_add := X291H.bV_add CW dV sdr
  b_smul := X291H.bV_smul CW dV sdr
  b_symm := X291H.bV_symm CW dV sdr
  jacobi := X291H.bV_jacobi CW dV sdr

/-- The transferred morphism. -/
def X291H.Fs : LInfMorphism K V W (X291H.LVs CW dV sdr) CW.alg where
  f := X291H.Fm CW.alg sdr.i sdr.h
  f_nil := rfl
  f_homog := fun xs hx hne => X291H.Fm_homog CW.alg sdr.i sdr.h sdr.i_homog sdr.h_homog
    xs.length xs le_rfl hx hne
  f_add := X291H.Fm_add CW dV sdr
  f_smul := X291H.Fm_smul CW dV sdr
  f_symm := X291H.Fm_symm CW dV sdr
  morph := X291H.Fm_morph CW dV sdr

end Hard

theorem OMA.solution : type_of% @OMA.S_mo_336749.main := by
  intro K W V _ _ _ _ _ GW GV CW dV sdr hnd
  refine ⟨X291H.LVs CW dV sdr, X291H.Fs CW dV sdr, ?_, ?_, ?_, ?_⟩
  · intro d v _
    simp [X291H.LVs, X291H.bV, listSum]
  · intro d v _
    exact X291H.Fm_one (K := K) CW.alg sdr.i sdr.h d v
  · refine ⟨?_, ?_, ?_, ?_, ?_, hnd, ?_⟩
    · intro x y z; simp [sdr.i_add, CW.isCyclic.add_left]
    · intro x y z; simp [sdr.i_add, CW.isCyclic.add_right]
    · intro c x y; simp [sdr.i_smul, CW.isCyclic.smul_left]
    · intro c x y; simp [sdr.i_smul, CW.isCyclic.smul_right]
    · intro dx x dy y hx hy
      exact CW.isCyclic.antisymm dx (sdr.i x) dy (sdr.i y) (sdr.i_homog _ _ hx) (sdr.i_homog _ _ hy)
    · exact X291H.bV_cyclic CW dV sdr
  · intro xs ys hx hy hxne hyne hl
    exact X291H.cyc_morph sdr xs ys hx hy hxne hyne hl
