import OMAStatements.S_mo_282234
import Mathlib

open OMA.S_mo_282234

namespace Herd
noncomputable section

variable {n : ℕ} {v : Fin n → ℝ × ℝ} {i j k g x : Fin n}
abbrev Pt := ℝ × ℝ

lemma dist_eq (a b : Fin n) :
    ccwDist a b = if a ≤ b then b.val - a.val else b.val + n - a.val := by
  unfold ccwDist
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

lemma dist_lt (a b : Fin n) : ccwDist a b < n := Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

lemma nxt (a : Fin n) : (nextIdx a).val = if a.val + 1 < n then a.val + 1 else 0 := by
  change (a.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show a.val + 1 = n by omega, Nat.mod_self]

lemma prv (a : Fin n) : (prevIdx a).val = if a.val = 0 then n - 1 else a.val - 1 := by
  change (a.val + n - 1) % n = _
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] lemma pn (a : Fin n) : prevIdx (nextIdx a) = a := by
  apply Fin.ext
  rw [prv, nxt]
  by_cases h : a.val + 1 < n
  · rw [if_pos h,if_neg (by omega)]
    omega
  · rw [if_neg h,if_pos rfl]
    omega

@[simp] lemma np (a : Fin n) : nextIdx (prevIdx a) = a := by
  apply Fin.ext
  rw [nxt, prv]
  split_ifs <;> omega

lemma ns (hn : 3 ≤ n) (a : Fin n) : nextIdx a ≠ a := by
  have := nxt a
  split at this <;> omega

lemma ps (hn : 3 ≤ n) (a : Fin n) : prevIdx a ≠ a := by
  have := prv a
  split at this <;> omega

lemma pns (hn : 3 ≤ n) (a : Fin n) : prevIdx a ≠ nextIdx a := by
  have := prv a
  have h := nxt a
  split at this <;> split at h <;> omega

lemma dn (a b : Fin n) (h : nextIdx b ≠ a) : ccwDist a (nextIdx b) = ccwDist a b + 1 := by
  have := nxt b
  rw [dist_eq, dist_eq]
  split at this <;> split_ifs <;> omega

lemma dp (a b : Fin n) (h : b ≠ a) : ccwDist a (prevIdx b) + 1 = ccwDist a b := by
  simpa using (dn a (prevIdx b) (by simpa using h)).symm

lemma dz (a b : Fin n) : ccwDist a b = 0 ↔ b = a := by
  rw [dist_eq]
  split <;> omega

lemma uniqueD (a : Fin n) {b c : Fin n} (h : ccwDist a b = ccwDist a c) : b = c := by
  rw [dist_eq, dist_eq] at h
  split_ifs at h <;> omega

lemma rev (a b : Fin n) (h : a ≠ b) : ccwDist a b + ccwDist b a = n := by
  rw [dist_eq, dist_eq]
  split_ifs <;> omega

lemma rotate (a b c : Fin n) (hb : b ≠ a) (hc : c ≠ a) (h : ccwDist a b < ccwDist a c) :
    ccwDist b c < ccwDist b a := by
  rw [dist_eq, dist_eq] at h ⊢
  split_ifs at * <;> omega

lemma cross_swap (a b : Pt) : cross2 a b = -cross2 b a := by
  unfold cross2
  ring

lemma dot_swap (a b : Pt) : dot2 a b = dot2 b a := by
  unfold dot2
  ring

lemma norm_pos {a b : Pt} (h : a ≠ b) : 0 < dot2 (a - b) (a - b) := by
  simp only [dot2, Prod.fst_sub, Prod.snd_sub, ← sq]
  rcases not_and_or.mp (mt Prod.ext_iff.mpr h) with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

lemma left (H : IsConvexPolygon v) (a b : Fin n) :
    0 ≤ cross2 (v (nextIdx a) - v a) (v b - v a) := by
  by_cases h : b = a
  · simp [h, cross2]
  by_cases e : b = nextIdx a
  · simp [e, cross2, mul_comm]
  exact (H.2 a b h e).le

lemma turn (H : IsConvexPolygon v) (a : Fin n) :
    0 < cross2 (v (nextIdx a) - v a) (v (prevIdx a) - v a) :=
  H.2 _ _ (ps H.1 _) (pns H.1 _)

lemma inj (H : IsConvexPolygon v) : Function.Injective v := by
  intro a b e
  by_contra h
  by_cases t : b = nextIdx a
  · have u := turn H a
    rw [← t, ← e] at u
    simp [cross2] at u
  · have u := H.2 a b (Ne.symm h) t
    rw [← e] at u
    simp [cross2] at u

lemma wedge (H : IsConvexPolygon v) (a b : Fin n) :
    0 ≤ cross2 (v b - v a) (v (prevIdx a) - v a) := by
  have h := left H (prevIdx a) b
  rw [np] at h
  simp only [cross2, Prod.fst_sub, Prod.snd_sub] at *
  linarith

lemma wedge_strict (H : IsConvexPolygon v) (a b : Fin n) (h : b ≠ a) (hp : b ≠ prevIdx a) :
    0 < cross2 (v b - v a) (v (prevIdx a) - v a) := by
  have t := H.2 (prevIdx a) b hp (by simpa using h)
  rw [np] at t
  simp only [cross2, Prod.fst_sub, Prod.snd_sub] at *
  linarith

lemma plucker (a b c d : Pt) :
    cross2 a c * cross2 b d =
      cross2 a b * cross2 c d + cross2 a d * cross2 b c := by
  unfold cross2
  ring

lemma cyc (a b c : Pt) : cross2 (b - a) (c - a) = cross2 (c - b) (a - b) := by
  simp only [cross2, Prod.fst_sub, Prod.snd_sub]
  ring

lemma tri (H : IsConvexPolygon v) (a b c : Fin n) (hb : b ≠ a)
    (h : ccwDist a b < ccwDist a c) : 0 < cross2 (v b - v a) (v c - v a) := by
  by_cases e : b = nextIdx a
  · subst b
    exact H.2 _ _ (fun t => by rw [(dz _ _).mpr t] at h; omega)
      (fun t => by rw [t] at h; omega)
  have hc : c ≠ a := fun t => by rw [(dz _ _).mpr t] at h; omega
  have hd := dp a c hc
  have h1 := dn a a (ns H.1 a)
  rw [(dz a a).mpr rfl] at h1
  have hb1 := (dz a b).not.mpr hb
  have hb2 : ccwDist a b ≠ ccwDist a (nextIdx a) := mt (uniqueD a) e
  have hp : prevIdx c ≠ a := (dz _ _).not.mp (by omega)
  have hp' : prevIdx c ≠ nextIdx a := fun t => by rw [t] at hd; omega
  have p := H.2 a (prevIdx c) hp hp'
  have q := H.2 a b hb e
  have r := H.2 (prevIdx c) a hp.symm (by simpa using hc.symm)
  rw [np, ← cyc (v a)] at r
  have s : 0 ≤ cross2 (v b - v a) (v (prevIdx c) - v a) := by
    by_cases t : b = prevIdx c
    · rw [t]
      exact le_of_eq (by unfold cross2; ring)
    · have ht := mt (uniqueD a) t
      exact (tri H a b (prevIdx c) hb (by omega)).le
  apply pos_of_mul_pos_right _ p.le
  rw [plucker]
  exact add_pos_of_pos_of_nonneg (mul_pos q r) (mul_nonneg (left H a c) s)
termination_by ccwDist a c
decreasing_by omega

lemma decomp (a b c u : Pt) :
    cross2 a b * dot2 c u = cross2 c b * dot2 a u + cross2 a c * dot2 b u := by
  unfold cross2 dot2
  ring

lemma cone_le (H : IsConvexPolygon v) (i : Fin n) {r u : Pt}
    (h : dot2 r (v (nextIdx i) - v i) ≤ 0) (h' : dot2 r (v (prevIdx i) - v i) ≤ 0)
    (p : 0 ≤ cross2 (v (nextIdx i) - v i) u) (q : 0 ≤ cross2 u (v (prevIdx i) - v i)) :
    dot2 r u ≤ 0 := by
  rw [dot_swap]
  rw [dot_swap] at h h'
  apply nonpos_of_mul_nonpos_right _ (turn H i)
  rw [decomp]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos q h) (mul_nonpos_of_nonneg_of_nonpos p h')

def seg (a b : Pt) (t : ℝ) : Pt := (1 - t) • a + t • b

@[simp] lemma seg0 (a b : Pt) : seg a b 0 = a := by simp [seg]
@[simp] lemma seg1 (a b : Pt) : seg a b 1 = b := by simp [seg]

lemma sm1 (t : ℝ) (p : Pt) : (t • p).1 = t*p.1 := rfl
lemma sm2 (t : ℝ) (p : Pt) : (t • p).2 = t*p.2 := rfl

lemma cross_seg (a b c d : Pt) (t : ℝ) :
    cross2 d (seg a b t - c) = (1-t) * cross2 d (a-c) + t * cross2 d (b-c) := by
  simp only [seg, cross2, Prod.fst_add, Prod.snd_add, Prod.snd_sub, Prod.fst_sub,
    sm1, sm2]
  ring

lemma boundary_subset (H : IsConvexPolygon v) : polygonBoundary v ⊆ polygonSet v := by
  intro p h
  obtain ⟨a,t,ht,ht',rfl⟩ := Set.mem_iUnion.mp h
  intro b
  change 0 ≤ cross2 _ (seg (v a) (v (nextIdx a)) t - v b)
  rw [cross_seg]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (left H b a))
    (mul_nonneg ht (left H b _))

lemma tangent (a b : Pt) (u : Pt) (t : ℝ) :
    cross2 (b-a) (a + t • u - a) = t * cross2 (b-a) u ∧
    cross2 (a-b) (a + t • u - b) = t * cross2 u (b-a) := by
  simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.snd_sub, Prod.fst_sub,
    sm1, sm2]
  constructor <;> ring

lemma vertex_stuck (H : IsConvexPolygon v) (hi : i ≠ g)
    (h : dot2 (v i - v x) (v (nextIdx i) - v i) ≤ 0)
    (h' : dot2 (v i - v x) (v (prevIdx i) - v i) ≤ 0) :
    IsStuck v g (v x) (v i) := by
  refine ⟨Set.mem_iUnion.mpr ⟨i,0,le_rfl,zero_le_one,(seg0 _ _).symm⟩,
    (inj H).ne hi, ?_⟩
  rintro u ⟨t,ht,hu⟩
  have hm := boundary_subset H (hu t ht le_rfl)
  have p := hm i
  have q := hm (prevIdx i)
  rw [np] at q
  rw [(tangent (v i) (v (nextIdx i)) u t).1] at p
  rw [(tangent (v i) (v (prevIdx i)) u t).2] at q
  exact cone_le H i h h' (nonneg_of_mul_nonneg_right p ht) (nonneg_of_mul_nonneg_right q ht)

lemma hit_vertex (H : IsConvexPolygon v) (h : i ≠ x) :
    IsRadialHit v (v x) (v i) (v i) := by
  refine ⟨fun a => left H a i, 1, le_rfl, by simp, ?_⟩
  intro t ht hm
  obtain ⟨a,ha,hb⟩ : ∃ a, cross2 (v (nextIdx a) - v a) (v i - v a) = 0 ∧
      0 < cross2 (v (nextIdx a) - v a) (v x - v a) := by
    by_cases e : x = nextIdx i
    · refine ⟨prevIdx i, ?_, H.2 _ _ (by rw [e]; exact (pns H.1 i).symm) (by simpa using h.symm)⟩
      rw [np]
      unfold cross2
      ring
    exact ⟨i, by simp [cross2], H.2 _ _ h.symm e⟩
  have m := hm a
  rw [show v x + t • (v i - v x) = seg (v x) (v i) t by
    unfold seg; rw [sub_smul, one_smul, smul_sub]; abel, cross_seg, ha, mul_zero, add_zero] at m
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hb).not_ge m

lemma survives (H : IsConvexPolygon v) {S : Set Pt} (hs : v i ∈ S)
    (h : i ≠ x) (st : IsStuck v g (v x) (v i)) : v i ∈ afterBark v g (v x) S :=
  ⟨st.2.1, v i, hs, v i, hit_vertex H h, .refl, Or.inr st⟩

lemma nonacute (H : IsConvexPolygon v) (hi : IsNonObtuseVertex v i) (j : Fin n) :
    0 ≤ dot2 (v j - v i) (v (nextIdx i) - v i) ∧
    0 ≤ dot2 (v j - v i) (v (prevIdx i) - v i) := by
  unfold IsNonObtuseVertex at hi
  have q := wedge H i j
  have p := left H i j
  constructor
  · apply nonneg_of_mul_nonneg_right _ (turn H i)
    rw [decomp]
    exact add_nonneg (mul_nonneg q (norm_pos ((inj H).ne (ns H.1 i))).le) (mul_nonneg p hi)
  · apply nonneg_of_mul_nonneg_right _ (turn H i)
    rw [decomp, dot_swap (v (nextIdx i) - v i)]
    exact add_nonneg (mul_nonneg q hi) (mul_nonneg p (norm_pos ((inj H).ne (ps H.1 i))).le)

lemma perm (H : IsConvexPolygon v) (hi : IsNonObtuseVertex v i) (hg : i ≠ g) :
    IsStuck v g (v x) (v i) := by
  obtain ⟨p,q⟩ := nonacute H hi x
  apply vertex_stuck H hg <;> simp only [dot2, Prod.fst_sub, Prod.snd_sub] at p q ⊢ <;> linarith

lemma dog_free {k : ℕ} {d : Fin k → Fin n} {S : Fin (k+1) → Set Pt}
    (hw : ∀ (a : ℕ) (ha : a+1 < k), ClearedBoundaryReachable v g
      (S ⟨a+1,by omega⟩) (d ⟨a,by omega⟩) (d ⟨a+1,ha⟩))
    (a : ℕ) (ha : a+1 < k) : v (d ⟨a+1,ha⟩) ∉ S ⟨a+1,by omega⟩ := by
  rcases hw a ha with h | h
  · generalize d ⟨a,by omega⟩ = b at h
    generalize d ⟨a+1,ha⟩ = c at h ⊢
    have he : shiftIdx b (ccwDist b c) = c := by
      apply Fin.ext
      change (b.val + ccwDist b c) % n = _
      rw [dist_eq]
      split
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    exact he ▸ (h.1 _ le_rfl).2
  · have t := (h.1 0 (Nat.zero_le _)).2
    simpa [shiftIdx, Nat.mod_eq_of_lt] using t

lemma needed (H : IsConvexPolygon v) {k : ℕ} (hk : IsKHerdable v g x k) :
    nonObtuseCount v ≤ 2 := by
  classical
  obtain ⟨hk,d,S,_,hd,hS,hb,hw,he⟩ := hk
  have incl : Finset.univ.filter (IsNonObtuseVertex v) ⊆ ({x,g} : Finset (Fin n)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! e
    have all (a : ℕ) (ha : a ≤ k) : v i ∈ S ⟨a,by omega⟩ := by
      induction a with
      | zero =>
        rw [hS]
        exact ⟨fun j => left H j i, (inj H).ne e.1⟩
      | succ a ih =>
        have hprev := ih (by omega)
        rw [hb ⟨a,by omega⟩]
        apply survives H hprev _ (perm H hi' e.2)
        cases a with
        | zero => rw [hd]; exact e.1
        | succ a =>
          intro heq
          exact dog_free hw a (by omega) (heq ▸ hprev)
    have := all k le_rfl
    rw [he] at this
    exact this
  exact (Finset.card_le_card incl).trans (Finset.card_le_two)

def step (o : Bool) (a : Fin n) := if o then nextIdx a else prevIdx a
def D (o : Bool) (a b : Fin n) := if o then ccwDist a b else ccwDist b a

variable {o : Bool}

lemma d0 (o : Bool) (a b : Fin n) : D o a b = 0 ↔ b = a := by
  cases o
  · exact (dz b a).trans eq_comm
  · exact dz a b

lemma invStep (o : Bool) (a : Fin n) : step (!o) (step o a) = a := by
  cases o <;> simp [step]

lemma step_ne (H : IsConvexPolygon v) (o : Bool) (a : Fin n) : step o a ≠ a := by
  cases o
  · exact ps H.1 _
  · exact ns H.1 _

lemma ds (o : Bool) (a b : Fin n) (e : step o b ≠ a) : D o a (step o b) = D o a b + 1 := by
  cases o
  · change ccwDist (prevIdx b) a = ccwDist b a + 1
    change prevIdx b ≠ a at e
    by_cases h : b = a
    · subst b
      rw [(dz a a).mpr rfl]
      have t := dn (prevIdx a) (prevIdx a) (by simpa using e.symm)
      rwa [np, (dz _ _).mpr rfl] at t
    have := rev (prevIdx b) a e
    have := rev b a h
    have := dp a b h
    omega
  · exact dn a b e

lemma dnext (H : IsConvexPolygon v) (o : Bool) (a : Fin n) :
    D o a (step o a) = 1 := by
  rw [ds o a a (step_ne H o a), (d0 _ _ _).mpr rfl]

lemma edge_mem (o : Bool) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    seg (v i) (v (step o i)) t ∈ polygonBoundary v := by
  cases o
  · refine Set.mem_iUnion.mpr ⟨prevIdx i, 1-t, by linarith, by linarith, ?_⟩
    simp [step, seg, add_comm]
  · exact Set.mem_iUnion.mpr ⟨i,t,ht,ht',rfl⟩

lemma stuck_dot {p : Pt} (s : IsStuck v g (v x) p)
    (o : Bool) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (e : p = seg (v i) (v (step o i)) t) :
    dot2 (v i - v x) (v (step o i) - v i) ≤ 0 := by
  subst p
  let b := v (step o i)
  have q := s.2.2 (b - v i) (by
    refine ⟨1-t, by linarith, fun ε h h' => ?_⟩
    have eq : seg (v i) b t + ε • (b - v i) = seg (v i) b (t+ε) := by
      ext <;> simp only [seg,Prod.fst_add,Prod.snd_add,sm1,sm2,Prod.fst_sub,Prod.snd_sub] <;> ring
    rw [eq]
    exact edge_mem o i (by linarith : 0 ≤ t+ε) (by linarith))
  have hnorm : 0 ≤ dot2 (b-v i) (b-v i) := by
    unfold dot2
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  change dot2 (seg (v i) b t - v x) (b-v i) ≤ 0 at q
  change dot2 (v i - v x) (b-v i) ≤ 0
  have z := mul_nonneg ht hnorm
  simp only [dot2, seg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    sm1, sm2] at q z ⊢
  linarith

def Good (v : Fin n → Pt) (g x : Fin n) (o : Bool) :=
  ∀ i, i ≠ x → D o x i < D o x g → 0 < dot2 (v i - v x) (v (step o i) - v i)

lemma back_lt (o : Bool) (x i : Fin n) (hi : i ≠ x) :
    D o x (step (!o) i) < D o x i := by
  have e : step o (step (!o) i) = i := by simpa using invStep (!o) i
  have d := ds o x (step (!o) i) (by rwa [e])
  rw [e] at d
  exact Nat.lt_of_succ_le d.ge

lemma one_good (H : IsConvexPolygon v) (hk : IsKHerdable v g x 1) (o : Bool)
    (i : Fin n) (hi : i ≠ x) (hg : D o x i < D o x g) :
    0 < dot2 (v i - v x) (v (step o i)-v i) := by
  have hk' := hk
  obtain ⟨_,d,S,_,hd,hS,hb,_,he⟩ := hk
  have hn := hb ⟨0,by decide⟩
  change S ⟨1,by decide⟩ = afterBark v g (v (d ⟨0,by decide⟩)) (S ⟨0,by decide⟩) at hn
  rw [hd, hS, he] at hn
  by_contra! bad
  let j := step (!o) i
  have ej : step o j = i := by simpa [j] using invStep (!o) i
  have pos : 0 ≤ dot2 (v j - v x) (v i - v j) := by
    by_cases h : j = x
    · simp [h, dot2]
    have prev := one_good H hk' o j h ((back_lt o x i hi).trans hg)
    rw [ej] at prev
    exact prev.le
  have hn' := norm_pos ((inj H).ne (step_ne H (!o) i))
  change 0 < dot2 (v j - v i) (v j - v i) at hn'
  have hb' : dot2 (v i - v x) (v j - v i) ≤ 0 := by
    simp only [dot2, Prod.fst_sub, Prod.snd_sub] at pos hn' ⊢
    linarith
  have ig : i ≠ g := fun t => by rw [t] at hg; omega
  have st : IsStuck v g (v x) (v i) := by
    cases o
    · exact vertex_stuck H ig hb' bad
    · exact vertex_stuck H ig bad hb'
  have hm := survives H (S := polygonSet v \ {v x})
    ⟨fun a => left H a i, (inj H).ne hi⟩ hi st
  rw [← hn] at hm
  exact hm
termination_by D o x i
decreasing_by exact back_lt o x i hi

lemma step_inv (o : Bool) (i : Fin n) : step o (step (!o) i) = i := by
  cases o <;> simp [step]

lemma dr (o : Bool) (a b : Fin n) (h : a ≠ b) : D o a b + D o b a = n := by
  cases o
  · exact rev _ _ h.symm
  · exact rev _ _ h

lemma dropD (o : Bool) (a b : Fin n) (h : a ≠ b) :
    D o (step o a) b + 1 = D o a b := by
  cases o
  · exact dp b a h
  · have e := dr true a b h
    by_cases t : step true a = b
    · rw [← t, (d0 _ _ _).mpr rfl]
      have q := ds true a a (by rw [t]; exact h.symm)
      rw [(d0 _ _ _).mpr rfl] at q
      omega
    have := dr true (step true a) b t
    have := ds true b a t
    omega

lemma dlt (o : Bool) (a b : Fin n) : D o a b < n := by
  cases o <;> exact dist_lt _ _

lemma du (o : Bool) (a : Fin n) {b c : Fin n} (h : D o b a = D o c a) : b = c := by
  by_cases hb : b = a
  · rw [(d0 _ _ _).mpr hb.symm] at h
    exact hb.trans ((d0 _ _ _).mp h.symm)
  by_cases hc : c = a
  · rw [(d0 _ _ _).mpr hc.symm] at h
    exact ((d0 _ _ _).mp h).symm.trans hc.symm
  have := dr o b a hb
  have := dr o c a hc
  cases o
  · exact uniqueD a h
  · apply uniqueD a
    simp only [D, if_true] at *
    omega

lemma orderD (o : Bool) (x i g : Fin n) (hi : i ≠ x) (hg : i ≠ g) (hx : x ≠ g) :
    D o x i < D o x g ↔ D o i g < D o x g := by
  cases o <;> simp only [D, Bool.false_eq_true, if_false, if_true, dist_eq] <;>
    split_ifs <;> omega

lemma flipD (o : Bool) (a b : Fin n) : D (!o) a b = D o b a := by cases o <;> rfl

lemma seg_flip (a b : Pt) (t : ℝ) : seg a b t = seg b a (1-t) := by
  simp [seg, add_comm]

lemma rep (o : Bool) {p : Pt} (h : p ∈ polygonBoundary v) :
    ∃ (i : Fin n) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ p = seg (v i) (v (step o i)) t := by
  obtain ⟨a,t,ht,ht',rfl⟩ := Set.mem_iUnion.mp h
  change ∃ _ _, _ ∧ _ ∧ seg (v a) (v (nextIdx a)) t = _
  cases o
  · rcases ht.eq_or_lt with e|e
    · exact ⟨a,0,le_rfl,zero_lt_one,by simp [← e]⟩
    · exact ⟨nextIdx a,1-t,by linarith,by linarith,by rw [seg_flip]; simp [step]⟩
  · rcases ht'.eq_or_lt with e|e
    · exact ⟨nextIdx a,0,le_rfl,zero_lt_one,by simp [e]⟩
    · exact ⟨a,t,ht,e,rfl⟩

lemma stuck_excl (H : IsConvexPolygon v) {p : Pt} (s : IsStuck v g (v x) p)
    (hp : p ≠ v x) (o : Bool) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (e : p = seg (v i) (v (step o i)) t) : i ≠ x := by
  intro he
  subst i
  subst p
  have ht0 : 0 < t := ht.lt_of_ne (by intro z; apply hp; simp [← z])
  have h := s.2.2 (v (step o x) - v x) (by
    refine ⟨1-t,by linarith, fun ε h h' => ?_⟩
    have eq : seg (v x) (v (step o x)) t + ε • (v (step o x) - v x) =
        seg (v x) (v (step o x)) (t+ε) := by
      ext <;> simp only [seg,Prod.fst_add,Prod.snd_add,sm1,sm2,Prod.fst_sub,Prod.snd_sub] <;> ring
    rw [eq]
    exact edge_mem o x (by linarith : 0 ≤ t+ε) (by linarith))
  have a := mul_pos ht0 (norm_pos ((inj H).ne (step_ne H o x)))
  simp only [dot2, seg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    sm1, sm2] at h a
  linarith

lemma slide_ne {p q : Pt} (h : EdgeSlide v g (v x) p q) : q ≠ v x := by
  intro eqx
  subst q
  obtain ⟨_,a,b,r,t,_,_,hrt,_,_,eq,H⟩ := h
  have ht := (H r le_rfl hrt).2
  rw [eq] at ht
  have hz : 0 ≤ dot2 (b-a) (b-a) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have ha := mul_nonneg (sub_nonneg.mpr hrt.le) hz
  simp only [dot2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    sm1, sm2] at ht ha
  linarith

lemma radial_ne {p s : Pt} (h : IsRadialHit v (v x) s p) : p ≠ v x := by
  obtain ⟨hp,t,ht,e,m⟩ := h
  intro eq
  rw [eq] at e
  have et : (0 : Pt) = t • (s - v x) := by exact add_left_cancel (a := v x) (by simpa using e)
  have hs := sub_eq_zero.mp ((smul_eq_zero.mp et.symm).resolve_left (by linarith))
  apply m (t+1) (by linarith)
  simpa [hs,eq] using hp

lemma after_st {S : Set Pt} {p : Pt} (h : p ∈ afterBark v g (v x) S) :
    IsStuck v g (v x) p ∧ p ≠ v x := by
  obtain ⟨hg,s,_,a,ha,sl,h⟩ := h
  refine ⟨h.resolve_left hg, ?_⟩
  clear h hg
  induction sl with
  | refl => exact radial_ne ha
  | tail _ he _ => exact slide_ne he

def Ahead (v : Fin n → Pt) (g : Fin n) (o : Bool) (r : ℕ) (p : Pt) :=
  ∃ (i : Fin n) (t : ℝ), 0 < D o i g ∧ D o i g < r ∧ 0 ≤ t ∧ t < 1 ∧
    p = seg (v i) (v (step o i)) t

lemma lastD (H : IsConvexPolygon v) (o : Bool) (g : Fin n) : D o (step o g) g + 1 = n := by
  have h := dr o (step o g) g (step_ne H o g)
  rwa [dnext H] at h

lemma first_clear (H : IsConvexPolygon v) (hx : x ≠ g) (hg : Good v g x (!o))
    {S : Set Pt} {p : Pt} (h : p ∈ afterBark v g (v x) S) :
    Ahead v g o (D o x g) p := by
  obtain ⟨s,hp⟩ := after_st h
  obtain ⟨i,t,ht,ht',e⟩ := rep o s.1
  have hi := stuck_excl H s hp o ht ht' e
  have hbad (j : Fin n) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1)
      (ej : p = seg (v j) (v (step (!o) j)) u) : D o j g ≤ D o x g := by
    by_contra! htj
    have hj := stuck_excl H s hp (!o) hu hu' ej
    have hjg : j ≠ g := fun t => by rw [t, (d0 _ _ _).mpr rfl] at htj; omega
    have hr := dr o j g hjg
    have hr' := dr o x g hx
    have hh := (orderD (!o) x j g hj hjg hx).mpr (by rw [flipD,flipD]; omega)
    exact (hg j hj hh).not_ge (stuck_dot s (!o) j hu hu' ej)
  refine ⟨i,t,?_,?_,ht,ht',e⟩
  · by_contra! h0
    have eq := (d0 o i g).mp (by omega)
    subst i
    have htp : 0 < t := ht.lt_of_ne (by intro z; apply s.2.1; rw [e,← z,seg0])
    have f : p = seg (v (step o g)) (v (step (!o) (step o g))) (1-t) := by
      rw [invStep,e,seg_flip]
    have h' := hbad _ _ (by linarith : 0 ≤ 1-t) (by linarith) f
    have hh := stuck_excl H s hp (!o) (by linarith : 0 ≤ 1-t) (by linarith) f
    have := mt (du o g) hh
    have := dlt o x g
    have := lastD H o g
    omega
  · have hne := mt (du o g) hi
    rcases ht.eq_or_lt with z|z
    · have := hbad i 0 le_rfl zero_lt_one (by rw [e,← z,seg0,seg0])
      omega
    · have f : p = seg (v (step o i)) (v (step (!o) (step o i))) (1-t) := by
        rw [invStep,e,seg_flip]
      have := hbad _ _ (by linarith : 0 ≤ 1-t) (by linarith) f
      have hh := stuck_excl H s hp (!o) (by linarith : 0 ≤ 1-t) (by linarith) f
      have := mt (du o g) hh
      by_cases ig : i = g
      · rw [ig,(d0 _ _ _).mpr rfl]
        exact Nat.pos_of_ne_zero ((d0 _ _ _).not.mpr hx.symm)
      have := dropD o i g ig
      omega

lemma one_suff (H : IsConvexPolygon v) (hx : x ≠ g)
    (a : Good v g x true) (b : Good v g x false) : IsKHerdable v g x 1 := by
  let A := polygonSet v \ {v x}
  have hempty : afterBark v g (v x) A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨i,t,hi,hi',ht,ht',e⟩ := first_clear (o := true) H hx b hp
    have ig : i ≠ g := fun t => by rw [t,(d0 _ _ _).mpr rfl] at hi; omega
    have ix : i ≠ x := fun t => by rw [t] at hi'; omega
    exact (a i ix ((orderD true x i g ix ig hx).mpr hi')).not_ge
      (stuck_dot (after_st hp).1 true i ht ht' e)
  refine ⟨le_rfl,fun _ => x,fun j => if j.val = 0 then A else ∅,
    fun _ => hx, fun _ => rfl,rfl,?_,by intro i hi; omega,rfl⟩
  intro i
  fin_cases i
  exact hempty.symm

def wall (v : Fin n → Pt) (o : Bool) (j : Fin n) (p : Pt) :=
  if o then cross2 (v (nextIdx j) - v j) (p - v j)
  else cross2 (v j - v (prevIdx j)) (p - v (prevIdx j))

lemma wall_p {p : Pt} (h : p ∈ polygonSet v) (o : Bool) (j : Fin n) : 0 ≤ wall v o j p := by
  cases o
  · simpa [wall,np] using h (prevIdx j)
  · exact h j

lemma wall_zero (v : Fin n → Pt) (o : Bool) (j : Fin n) (t : ℝ) :
    wall v o j (seg (v j) (v (step o j)) t) = 0 := by
  cases o <;> simp only [wall,step,Bool.false_eq_true,if_false,if_true,cross_seg] <;>
    simp [cross2,mul_comm]

lemma wall_strict (H : IsConvexPolygon v) {o : Bool} (hi : i ≠ j) (hi' : i ≠ step o j) :
    0 < wall v o j (v i) := by
  cases o
  · simpa [wall] using H.2 (prevIdx j) i hi' (by simpa using hi)
  · exact H.2 j i hi hi'

lemma wall_seg (o : Bool) (j : Fin n) (a b : Pt) (t : ℝ) :
    wall v o j (seg a b t) = (1-t)*wall v o j a + t*wall v o j b := by
  cases o <;> simp [wall, cross_seg]

lemma incident (H : IsConvexPolygon v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (h : wall v o j (seg (v i) (v (step o i)) t) = 0) : i = j ∨ i = step o j := by
  by_contra! bad
  rw [wall_seg] at h
  have p := mul_pos (sub_pos.mpr ht') (wall_strict H (o := o) bad.1 bad.2)
  have q := mul_nonneg ht (wall_p (v := v) (p := v (step o i)) (fun a => left H a _) o j)
  linarith

lemma radial_fix (H : IsConvexPolygon v) {p q : Pt} (a : Ahead v g o (D o x g) p)
    (h : IsRadialHit v (v x) p q) : q = p := by
  obtain ⟨i,t,hi,hx,_,_,rfl⟩ := a
  obtain ⟨hq,r,hr,rfl,_⟩ := h
  have ig : i ≠ g := fun e => by rw [e,(d0 _ _ _).mpr rfl] at hi; omega
  have d := dropD o i g ig
  have w := wall_strict H (o := o) (i := x) (j := i)
    (by intro e; rw [e] at hx; omega) (by intro e; rw [e] at hx; omega)
  have u := wall_p hq o i
  rw [show ∀ a b : Pt, a + r • (b-a) = seg a b r from fun a b => by
    unfold seg; rw [sub_smul,one_smul,smul_sub]; abel,wall_seg,wall_zero,mul_zero,add_zero] at u
  have : r = 1 := le_antisymm (by nlinarith) hr
  simp [this]

lemma edge_form (o : Bool) {p q : Pt} (h : EdgeSlide v g (v x) p q) :
    ∃ (j : Fin n) (t : ℝ), wall v o j p = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      q = seg (v j) (v (step o j)) t := by
  obtain ⟨a,b,c,r,t,h,hr,hrt,ht,ep,eq,_⟩ := h
  change p = seg b c r at ep
  change q = seg b c t at eq
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases o
    · refine ⟨nextIdx a,1-t,?_,by linarith,by linarith,?_⟩
      · rw [ep,seg_flip]
        simpa [step] using wall_zero v false (nextIdx a) (1-r)
      · rw [eq,seg_flip]; simp [step]
    · exact ⟨a,t,ep.symm ▸ wall_zero v true a r,by linarith,ht,eq⟩
  · cases o
    · refine ⟨nextIdx a,t,?_,by linarith,ht,?_⟩
      · rw [ep]
        simpa [step] using wall_zero v false (nextIdx a) r
      · simpa [step] using eq
    · refine ⟨a,1-t,?_,by linarith,by linarith,?_⟩
      · rw [ep,seg_flip]; exact wall_zero v true a _
      · rw [eq,seg_flip]; rfl

lemma adj_wall (H : IsConvexPolygon v) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (h : wall v o j (seg (v i) (v (step o i)) t) = 0) :
    i = j ∨ (i = step o j ∧ t = 0) := by
  rcases incident H ht ht' h with e|e
  · exact Or.inl e
  right
  refine ⟨e,?_⟩
  subst i
  by_contra t0
  have sn : step o (step o j) ≠ j := by
    intro he
    have hh := congrArg (step (!o)) he
    rw [invStep] at hh
    cases o
    · exact pns H.1 j hh
    · exact pns H.1 j hh.symm
  have hs := wall_strict H (o := o) sn (step_ne H o _)
  have hp := wall_p (v := v) (p := v (step o j)) (fun a => left H a _) o j
  rw [wall_seg] at h
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) hp)
    (mul_pos (lt_of_le_of_ne ht (Ne.symm t0)) hs)).ne' h

lemma slide_keep (H : IsConvexPolygon v) (_hx : x ≠ g) {p q : Pt}
    (a : Ahead v g o (D o x g) p) (sl : SlidesTo v g (v x) p q) :
    (Ahead v g o (D o x g + 1) q ∨ q = v g) ∧ q ≠ v x := by
  have start : (Ahead v g o (D o x g + 1) p ∨ p = v g) ∧ p ≠ v x := by
    obtain ⟨i,t,hi,hx',ht,ht',e⟩ := a
    refine ⟨Or.inl ⟨i,t,hi,by omega,ht,ht',e⟩, ?_⟩
    intro z
    have ig : i ≠ g := fun e => by rw [e,(d0 _ _ _).mpr rfl] at hi; omega
    have := dropD o i g ig
    have w := wall_strict H (o := o) (i := x) (j := i)
      (by intro e; rw [e] at hx'; omega) (by intro e; rw [e] at hx'; omega)
    rw [← z,e,wall_zero] at w
    exact lt_irrefl _ w
  clear a
  induction sl with
  | refl => exact start
  | @tail b c _ h ih =>
    refine ⟨?_,slide_ne h⟩
    have bg : b ≠ v g := by
      obtain ⟨_,_,_,r,_,_,_,hr,_,ep,_,m⟩ := h
      rw [ep]; exact (m r le_rfl hr).1
    obtain ⟨j,r,w,hr,hr',eq⟩ := edge_form o h
    obtain ⟨i,t,hi,hi',ht,ht',ep⟩ := ih.1.resolve_right bg
    rw [ep] at w
    have hj : 0 < D o j g ∧ D o j g ≤ D o x g := by
      rcases adj_wall H ht ht' w with e|⟨e,z⟩
      · subst i; omega
      subst i
      rw [z,seg0] at ep
      have ne : step o j ≠ x := fun e => ih.2 (ep.trans (congrArg v e))
      have := mt (du o g) ne
      have jg : j ≠ g := by
        intro t
        subst j
        have := lastD H o g
        have := dlt o x g
        omega
      have := dropD o j g jg
      omega
    rcases hr'.eq_or_lt with t1|t1
    · rw [t1,seg1] at eq
      by_cases eg : step o j = g
      · exact Or.inr (eq.trans (congrArg v eg))
      have jg : j ≠ g := fun e => by rw [e,(d0 _ _ _).mpr rfl] at hj; omega
      have := dropD o j g jg
      have := (d0 o (step o j) g).not.mpr (Ne.symm eg)
      exact Or.inl ⟨step o j,0,by omega,by omega,le_rfl,zero_lt_one,by rw [seg0,eq]⟩
    · exact Or.inl ⟨j,r,hj.1,by omega,hr,t1,eq⟩

lemma propagate (H : IsConvexPolygon v) (hx : x ≠ g) {S : Set Pt}
    (hS : ∀ p ∈ S, Ahead v g o (D o x g) p) {q : Pt}
    (h : q ∈ afterBark v g (v x) S) : Ahead v g o (D o x g) q := by
  have s := (after_st h).1
  obtain ⟨hg,p,hp,b,hb,sl,_⟩ := h
  rw [radial_fix H (hS p hp) hb] at sl
  obtain ⟨h,hx'⟩ := slide_keep H hx (hS p hp) sl
  obtain ⟨i,t,hi,hi',ht,ht',e⟩ := h.resolve_right hg
  have := mt (du o g) (stuck_excl H s hx' o ht ht' e)
  exact ⟨i,t,hi,by omega,ht,ht',e⟩

lemma advance (_H : IsConvexPolygon v) (h : ¬IsNonObtuseVertex v (step o x))
    {S : Set Pt} {q : Pt} (hq : q ∈ afterBark v g (v x) S)
    (a : Ahead v g o (D o x g) q) (hx : x ≠ g) :
    Ahead v g o (D o (step o x) g) q := by
  obtain ⟨i,t,hi,hi',ht,ht',e⟩ := a
  have ne : i ≠ step o x := by
    intro he
    subst i
    have z := stuck_dot (after_st hq).1 o _ ht ht' e
    apply h
    unfold IsNonObtuseVertex
    cases o <;> simp only [step,Bool.false_eq_true,if_false,if_true,np,pn,
      dot2,Prod.fst_sub,Prod.snd_sub] at z ⊢ <;> linarith
  have := mt (du o g) ne
  have := dropD o x g hx
  exact ⟨i,t,hi,by omega,ht,ht',e⟩

lemma walk (H : IsConvexPolygon v) (hx : x ≠ g) (hy : step o x ≠ g)
    {S : Set Pt} (h : ∀ p ∈ S, Ahead v g o (D o (step o x) g) p) :
    ClearedBoundaryReachable v g S x (step o x) := by
  have hwall (p : Pt) (hp : p ∈ S) : wall v o x p ≠ 0 := by
    obtain ⟨i,t,_,hi,ht,ht',e⟩ := h p hp
    rw [e]
    intro z
    have := dropD o x g hx
    rcases incident H ht ht' z with rfl|rfl <;> omega
  have hw (t : ℝ) : seg (v x) (v (step o x)) t ∉ S :=
    fun hp => hwall _ hp (wall_zero v o x t)
  have h0 := hw 0
  have h1 := hw 1
  rw [seg0] at h0
  rw [seg1] at h1
  have aux (a : Fin n) (ha : a ≠ g) (hb : nextIdx a ≠ g) (sa : v a ∉ S)
      (sb : v (nextIdx a) ∉ S) (he : ∀ t, seg (v a) (v (nextIdx a)) t ∉ S) :
      ClearedCCWChain v g S a (nextIdx a) := by
    unfold ClearedCCWChain
    rw [show ccwDist a (nextIdx a) = 1 from dnext H true a]
    have hz : shiftIdx a 0 = a := by simp [shiftIdx, Nat.mod_eq_of_lt]
    constructor
    · intro m hm
      interval_cases m
      · rw [hz]; exact ⟨ha,sa⟩
      · exact ⟨hb,sb⟩
    · intro m hm
      rw [show m = 0 by omega,hz]
      exact Set.disjoint_left.mpr (by rintro _ ⟨t,_,_,rfl⟩; exact he t)
  cases o
  · right
    apply (show ClearedCCWChain v g S (prevIdx x) x from ?_)
    have t := aux (prevIdx x) hy (by rwa [np]) h1 (by rwa [np]) (by
      intro t
      rw [np,seg_flip]
      exact hw _)
    rwa [np] at t
  · exact Or.inl (aux x hx hy h0 h1 hw)

def Run (v : Fin n → Pt) (g x : Fin n) (S : Set Pt) (k : ℕ) :=
  ∃ (d : ℕ → Fin n) (s : ℕ → Set Pt), d 0 = x ∧ s 0 = S ∧ s k = ∅ ∧
    (∀ j < k, d j ≠ g ∧ s (j+1) = afterBark v g (v (d j)) (s j)) ∧
    ∀ j, j+1 < k → ClearedBoundaryReachable v g (s (j+1)) (d j) (d (j+1))

lemma sweep {x : Fin n} (H : IsConvexPolygon v) (hx : x ≠ g)
    (ho : ∀ i, i ≠ g → D o i g < D o x g → ¬IsNonObtuseVertex v i)
    (S : Set Pt) (a : ∀ p ∈ afterBark v g (v x) S, Ahead v g o (D o x g) p) :
    Run v g x S (max 1 (D o x g - 1)) := by
  let B := afterBark v g (v x) S
  have dd := dropD o x g hx
  have hh (hy : step o x ≠ g) (p : Pt) (hp : p ∈ B) :
      Ahead v g o (D o (step o x) g) p :=
    advance H (ho _ hy (by omega)) hp (a p hp) hx
  by_cases r : D o x g ≤ 2
  · have e : B = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro p hp
      by_cases hy : step o x = g
      · rw [hy,(d0 _ _ _).mpr rfl] at dd
        obtain ⟨i,_,hi,hi',_⟩ := a p hp
        omega
      obtain ⟨i,_,hi,hi',_⟩ := hh hy p hp
      omega
    rw [show max 1 (D o x g - 1) = 1 by omega]
    refine ⟨fun _ => x,fun j => if j=0 then S else B,rfl,rfl,e,?_,by intro j hj; omega⟩
    intro j hj
    rw [show j = 0 by omega]; exact ⟨hx,rfl⟩
  have hy : step o x ≠ g := fun t => by rw [t,(d0 _ _ _).mpr rfl] at dd; omega
  have ha (p : Pt) (hp : p ∈ afterBark v g (v (step o x)) B) :=
    propagate H hy (hh hy) hp
  obtain ⟨d,s,h0,s0,se,act,mv⟩ := sweep H hy
    (fun i h hi => ho i h (by omega)) B ha
  let k := max 1 (D o (step o x) g - 1)
  rw [show max 1 (D o x g - 1) = k+1 by unfold k; omega]
  refine ⟨(fun i => Nat.casesOn i x d), (fun i => Nat.casesOn i S s),rfl,rfl,se,?_,?_⟩
  · rintro (_|j) hj
    · exact ⟨hx,s0⟩
    · exact act j (Nat.lt_of_succ_lt_succ hj)
  · rintro (_|j) hj
    · change ClearedBoundaryReachable v g (s 0) x (d 0)
      rw [s0,h0]
      exact walk H hx hy (hh hy)
    · exact mv j (Nat.lt_of_succ_lt_succ hj)
termination_by D o x g
decreasing_by omega

lemma herd (H : IsConvexPolygon v) (hx : x ≠ g)
    (ho : ∀ i, i ≠ g → i ≠ x → ¬IsNonObtuseVertex v i) (a : Good v g x (!o)) :
    ∃ k, k ≤ n - 2 ∧ IsKHerdable v g x k := by
  have hl := H.1
  have := dlt o x g
  let k := max 1 (D o x g - 1)
  obtain ⟨d,s,h0,s0,se,act,mv⟩ := sweep H hx (o := o)
    (fun i h hi => ho i h (by intro t; rw [t] at hi; omega))
    (polygonSet v \ {v x}) (fun _ hp => first_clear H hx a hp)
  exact ⟨k,by unfold k; omega,by unfold k; omega,
    fun i => d i.val, fun i => s i.val, fun i => (act _ i.isLt).1, fun _ => h0,
    s0,fun i => (act _ i.isLt).2,mv,se⟩

lemma cone_pair (H : IsConvexPolygon v) (h : IsNonObtuseVertex v x) (a b : Fin n) :
    0 ≤ dot2 (v a-v x) (v b-v x) := by
  obtain ⟨p,q⟩ := nonacute H h b
  rw [dot_swap] at p q
  apply nonneg_of_mul_nonneg_right _ (turn H x)
  rw [decomp]
  exact add_nonneg (mul_nonneg (wedge H x a) p) (mul_nonneg (left H x a) q)

lemma strict_pair (H : IsConvexPolygon v) (h : IsNonObtuseVertex v x)
    (ha : i ≠ x) (ha' : i ≠ nextIdx x) (hb : j ≠ x) (hb' : j ≠ nextIdx x) :
    0 < dot2 (v i-v x) (v j-v x) := by
  obtain ⟨p,_⟩ := nonacute H h j
  rw [dot_swap] at p
  have q : 0 < dot2 (v (prevIdx x)-v x) (v j-v x) := by
    rw [dot_swap]
    apply pos_of_mul_pos_right _ (turn H x).le
    rw [decomp,dot_swap (v (nextIdx x)-v x)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (wedge H x j) h)
      (mul_pos (H.2 x j hb hb') (norm_pos ((inj H).ne (ps H.1 x))))
  apply pos_of_mul_pos_right _ (turn H x).le
  rw [decomp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (wedge H x i) p)
    (mul_pos (H.2 x i ha ha') q)

lemma project_le (a b c : Pt) (h : dot2 a b ≤ 0) (p : 0 < cross2 a b)
    (q : 0 < cross2 a c) (r : 0 ≤ cross2 b c) : dot2 a c ≤ 0 := by
  have n : 0 ≤ dot2 a a := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  apply nonpos_of_mul_nonpos_right _ p
  have t := mul_nonpos_of_nonneg_of_nonpos q.le h
  have u := mul_nonneg r n
  unfold dot2 cross2 at *
  linarith

lemma around (a b c : Pt) (p : 0 < cross2 a b) (q : 0 < cross2 b c)
    (r : dot2 a b ≤ 0) (s : dot2 b c ≤ 0) :
    cross2 a c ≤ 0 ∧ (cross2 a c = 0 → dot2 a b = 0) := by
  have eq : dot2 b b * cross2 a c = dot2 a b * cross2 b c + dot2 b c * cross2 a b := by
    unfold cross2 dot2
    ring
  have hb : 0 < dot2 b b := by
    by_cases h : b.1 = 0
    · have h' : b.2 ≠ 0 := by intro e; simp [cross2,h,e] at p
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  have t := mul_nonpos_of_nonpos_of_nonneg s p.le
  refine ⟨nonpos_of_mul_nonpos_right (eq.trans_le (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg r q.le) t)) hb,?_⟩
  intro h
  rw [h,mul_zero] at eq
  exact le_antisymm r (nonneg_of_mul_nonneg_left (by linarith : 0 ≤ dot2 a b * cross2 b c) q)

lemma rectangle (a b c d : Pt) (p : 0 < cross2 a b) (q : 0 < cross2 b c)
    (r : 0 < cross2 c d) (s : 0 < cross2 d a)
    (e : dot2 a b ≤ 0) (f : dot2 b c ≤ 0) (h : dot2 c d ≤ 0) (k : dot2 d a ≤ 0) :
    dot2 a b = 0 ∧ dot2 b c = 0 ∧ dot2 d a = 0 := by
  have x := around a b c p q e f
  have y := around c d a r s h k
  have z := around b c d q r f h
  have w := around d a b s p k e
  have t := cross_swap a c
  have u := cross_swap b d
  exact ⟨x.2 (by linarith [x.1,y.1]), z.2 (by linarith [z.1,w.1]), w.2 (by linarith [z.1,w.1])⟩

lemma good_side (H : IsConvexPolygon v) (hx : x ≠ g) (x0 : IsNonObtuseVertex v x)
    (g0 : IsNonObtuseVertex v g) (ho : ∀ i, i ≠ g → i ≠ x → ¬IsNonObtuseVertex v i) :
    Good v g x true ∨ Good v g x false := by
  by_contra! bad
  unfold Good at bad
  push Not at bad
  obtain ⟨⟨i,hi,di,bi⟩,⟨j,hj,dj,bj⟩⟩ := bad
  change ccwDist x i < ccwDist x g at di
  change ccwDist j x < ccwDist g x at dj
  have ig : i ≠ g := fun e => by rw [e] at di; omega
  have jg : j ≠ g := fun e => by rw [e] at dj; omega
  have hgj : ccwDist x g < ccwDist x j := by
    have := rev j x hj
    have := rev g x hx.symm
    omega
  let a := v i - v x
  let b := v g - v i
  let c := v j - v g
  let d := v x - v j
  have p : 0 < cross2 a b := by
    have := tri H x i g hi di
    unfold a b
    simp only [cross2,Prod.fst_sub,Prod.snd_sub] at this ⊢
    linarith
  have q : 0 < cross2 b c := by
    have t := tri H g j i jg (by
      have := rotate x g j hx.symm hj hgj
      have z := rotate x i g hi hx.symm di
      have u := rev g i ig.symm
      have w := rev i x hi
      have z' := (orderD true x i g hi ig hx).mp di
      change ccwDist i g < ccwDist x g at z'
      have := rev x g hx
      omega)
    unfold b c
    simp only [cross2,Prod.fst_sub,Prod.snd_sub] at t ⊢
    linarith
  have r : 0 < cross2 c d := by
    have := tri H x g j hx.symm hgj
    unfold c d
    simp only [cross2,Prod.fst_sub,Prod.snd_sub] at this ⊢
    linarith
  have s : 0 < cross2 d a := by
    have := tri H x i j hi (di.trans hgj)
    unfold d a
    simp only [cross2,Prod.fst_sub,Prod.snd_sub] at this ⊢
    linarith
  have e : dot2 a b ≤ 0 := by
    apply project_le a (v (nextIdx i)-v i) b bi _ p (left H i g)
    have t := H.2 i x hi.symm (by
      intro eq
      have m := rev i x hi
      have z := dnext H true i
      change ccwDist i (nextIdx i) = 1 at z
      rw [← eq] at z
      have := dist_lt x g
      omega)
    unfold a
    simp only [cross2,Prod.fst_sub,Prod.snd_sub] at t ⊢
    linarith
  have f : dot2 b c ≤ 0 := by
    have := cone_pair H g0 i j
    unfold b c
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at this ⊢
    linarith
  have u : dot2 c d ≤ 0 := by
    have h' : dot2 (v j-v x) (v g-v j) ≤ 0 := by
      have t := wedge_strict H j x hj.symm (by
        intro eq
        have z := dnext H false j
        change ccwDist (prevIdx j) j = 1 at z
        rw [← eq] at z
        have h1 := (dz x g).not.mpr hx.symm
        omega)
      have w := wedge H j g
      change dot2 (v j-v x) (v (prevIdx j)-v j) ≤ 0 at bj
      have u' := mul_nonpos_of_nonneg_of_nonpos r.le bj
      have z := mul_nonneg w (norm_pos ((inj H).ne hj)).le
      apply nonpos_of_mul_nonpos_right _ t
      unfold c d at u'
      simp only [dot2,cross2,Prod.fst_sub,Prod.snd_sub] at u' z ⊢
      linarith
    unfold c d
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at h' ⊢
    linarith
  have k' : dot2 d a ≤ 0 := by
    have := cone_pair H x0 i j
    unfold d a
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at this ⊢
    linarith
  obtain ⟨ab,_,da⟩ := rectangle a b c d p q r s e f u k'
  have inx : i = nextIdx x := by
    by_contra ne
    have h := strict_pair H x0 hi ne hj (by
      intro t
      rw [t] at hgj
      have := dnext H true x
      change ccwDist x (nextIdx x) = 1 at this
      omega)
    unfold a d at da
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at da h
    linarith
  have gn : g = nextIdx i := by
    by_contra ne
    have t := mul_pos (H.2 i g ig.symm ne) (norm_pos ((inj H).ne hi))
    have y := mul_nonpos_of_nonneg_of_nonpos p.le bi
    change cross2 a b * dot2 a (v (nextIdx i)-v i) ≤ 0 at y
    have eq : cross2 (v (nextIdx i)-v i) b * dot2 a a =
        cross2 a b * dot2 a (v (nextIdx i)-v i) - cross2 a (v (nextIdx i)-v i) * dot2 a b := by
      unfold cross2 dot2
      ring
    rw [ab,mul_zero,sub_zero] at eq
    exact t.not_ge (eq.trans_le y)
  apply ho i ig hi
  have px : prevIdx i = x := by rw [inx,pn]
  unfold IsNonObtuseVertex
  rw [px,← gn]
  unfold a b at ab
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at ab ⊢
  linarith

lemma enough (H : IsConvexPolygon v) (hc : nonObtuseCount v ≤ 2) :
    ∃ (g x : Fin n) (k : ℕ), k ≤ n-2 ∧ IsKHerdable v g x k := by
  classical
  have hl := H.1
  by_cases h : ∃ g x, g ≠ x ∧ IsNonObtuseVertex v g ∧ IsNonObtuseVertex v x
  · obtain ⟨g,x,hgx,hg,hx⟩ := h
    have ho (i : Fin n) (ig : i ≠ g) (ix : i ≠ x) : ¬IsNonObtuseVertex v i := by
      intro hi
      have hs : ({i,g,x} : Finset (Fin n)) ⊆ Finset.univ.filter (IsNonObtuseVertex v) := by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl|rfl <;> simp [*]
      have ht := (Finset.card_le_card hs).trans hc
      simp [ig,ix,hgx] at ht
    refine ⟨g,x,?_⟩
    rcases good_side H hgx.symm hx hg ho with p|p
    · exact herd (o := false) H hgx.symm ho p
    · exact herd (o := true) H hgx.symm ho p
  obtain ⟨g,hg⟩ : ∃ g, ∀ i, i ≠ g → ¬IsNonObtuseVertex v i := by
    by_cases e : ∃ i, IsNonObtuseVertex v i
    · obtain ⟨g,hg⟩ := e
      exact ⟨g, fun i hi hp => h ⟨i,g,hi,hp,hg⟩⟩
    exact ⟨⟨0,by omega⟩, fun i _ hi => e ⟨i,hi⟩⟩
  refine ⟨g,nextIdx g,herd (o := true) H (ns H.1 g) (fun i hi _ => hg i hi) ?_⟩
  intro i hi d
  change ccwDist i (nextIdx g) < ccwDist g (nextIdx g) at d
  have z := dnext H true g
  change ccwDist g (nextIdx g) = 1 at z
  have := (dz i (nextIdx g)).not.mpr hi.symm
  omega

lemma criterion (H : IsConvexPolygon v) (hx : x ≠ g) :
    IsKHerdable v g x 1 ↔ ∀ i, i ≠ x → i ≠ g →
      0 < dot2 (v i - v x) (v (towardGate g x i) - v i) := by
  have flip (i : Fin n) (hi : i ≠ x) (ig : i ≠ g) :
      ¬ccwDist x i < ccwDist x g ↔ ccwDist i x < ccwDist g x := by
    have := rev x i hi.symm
    have := rev x g hx
    have := mt (uniqueD x) ig
    omega
  constructor
  · intro hk i hi ig
    unfold towardGate
    split
    · exact one_good H hk true i hi ‹_›
    · exact one_good H hk false i hi ((flip i hi ig).mp ‹_›)
  · intro h
    apply one_suff H hx
    · intro i hi d
      change ccwDist x i < ccwDist x g at d
      have z := h i hi (fun e => by rw [e] at d; omega)
      rwa [towardGate,if_pos d] at z
    · intro i hi d
      change ccwDist i x < ccwDist g x at d
      have ig : i ≠ g := fun e => by rw [e] at d; omega
      have z := h i hi ig
      rwa [towardGate,if_neg ((flip i hi ig).mpr d)] at z

open Real

def circ (a : ℝ) : Pt := (cos a, sin a)

lemma chord (a t : ℝ) :
    circ (a + 2*t) - circ a = (-2*sin t*sin (a+t), 2*sin t*cos (a+t)) := by
  ext <;> simp only [circ,Prod.fst_sub,Prod.snd_sub,cos_sub_cos,sin_sub_sin,
    show (a + 2*t + a)/2 = a+t by ring, show (a + 2*t - a)/2 = t by ring]
  ring

lemma chord_cross (a s t : ℝ) :
    cross2 (circ (a + 2*s) - circ a) (circ (a + 2*t) - circ a) =
      4 * sin s * sin t * sin (t-s) := by
  rw [chord,chord,show t-s = (a+t)-(a+s) by ring,sin_sub]
  simp only [cross2]
  ring

lemma chord_dot (a s t : ℝ) :
    dot2 (circ a - circ (a - 2*s)) (circ (a + 2*t) - circ a) =
      4 * sin s * sin t * cos (s+t) := by
  have h := chord (a - 2*s) s
  rw [sub_add_cancel,show a - 2*s + s = a-s by ring] at h
  rw [h,chord,show s+t = (a+t)-(a-s) by ring,cos_sub (a+t) (a-s)]
  simp only [dot2]
  ring

def halfArc (a b : Fin n) : ℝ := (ccwDist a b : ℝ) * (π / n)
def angle (a : Fin n) : ℝ := 2 * π * a.val / n

lemma arcs (a b : Fin n) :
    regularPolygon n b = circ (angle a + 2 * halfArc a b) ∧
    regularPolygon n a = circ (angle b - 2 * halfArc a b) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
  change circ (angle b) = _ ∧ circ (angle a) = _
  unfold halfArc
  rw [dist_eq]
  split
  · have eq : angle a + 2 * ((↑(b.val - a.val) : ℝ) * (π/n)) = angle b := by
      rw [Nat.cast_sub (by omega)]
      unfold angle
      ring
    exact ⟨congrArg circ eq.symm, congrArg circ (by linarith)⟩
  · have eq : angle a + 2 * ((↑(b.val + n - a.val) : ℝ) * (π/n)) = angle b + 2*π := by
      rw [Nat.cast_sub (by omega),Nat.cast_add]
      unfold angle
      field_simp
      ring
    rw [eq,show angle b - 2 * ((↑(b.val + n - a.val) : ℝ) * (π/n)) =
      angle a - 2*π by linarith]
    simp [circ]

lemma half_bounds (a b : Fin n) (h : b ≠ a) : 0 < halfArc a b ∧ halfArc a b < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have d : (0 : ℝ) < ccwDist a b := by exact_mod_cast Nat.pos_of_ne_zero ((dz a b).not.mpr h)
  have e : (ccwDist a b : ℝ) < n := by exact_mod_cast dist_lt a b
  unfold halfArc
  refine ⟨mul_pos d (div_pos pi_pos hn),?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ hn,mul_comm]
  exact mul_lt_mul_of_pos_left e pi_pos

lemma half_step (hn : 3 ≤ n) (a : Fin n) : halfArc a (nextIdx a) = π / n := by
  simp [halfArc,dn a a (ns hn a),(dz a a).mpr rfl]

lemma reg_convex (hn : 5 ≤ n) : IsConvexPolygon (regularPolygon n) := by
  refine ⟨by omega,?_⟩
  intro a b h h'
  have hs := half_bounds a (nextIdx a) (ns (by omega) a)
  have ht := half_bounds a b h
  have hlt : halfArc a (nextIdx a) < halfArc a b := by
    have d := dn a a (ns (by omega) a)
    rw [(dz a a).mpr rfl] at d
    have := mt (uniqueD a) h'
    have := (dz a b).not.mpr h
    unfold halfArc
    apply mul_lt_mul_of_pos_right _ (div_pos pi_pos (by exact_mod_cast (show 0 < n by omega)))
    exact_mod_cast (show ccwDist a (nextIdx a) < ccwDist a b by omega)
  rw [(arcs a (nextIdx a)).1,(arcs a b).1]
  change 0 < cross2 (_ - circ (angle a)) (_ - circ (angle a))
  rw [chord_cross]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hs.1 hs.2))
    (sin_pos_of_pos_of_lt_pi ht.1 ht.2)) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith))

lemma reg_dot (a b c : Fin n) :
    dot2 (regularPolygon n b - regularPolygon n a) (regularPolygon n c - regularPolygon n b) =
      4 * sin (halfArc a b) * sin (halfArc b c) * cos (halfArc a b + halfArc b c) := by
  rw [(arcs a b).2, (arcs b c).1]
  exact chord_dot (angle b) (halfArc a b) (halfArc b c)

lemma reg_obtuse (hn : 5 ≤ n) : nonObtuseCount (regularPolygon n) = 0 := by
  classical
  have H := reg_convex hn
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : π / (n : ℝ) < π/4 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have bad (a : Fin n) : ¬ IsNonObtuseVertex (regularPolygon n) a := by
    have d := reg_dot (prevIdx a) a (nextIdx a)
    have hp := half_step H.1 (prevIdx a)
    rw [np] at hp
    rw [hp,half_step H.1] at d
    have b := half_bounds a (nextIdx a) (ns H.1 a)
    rw [half_step H.1] at b
    have hs := sin_pos_of_pos_of_lt_pi b.1 b.2
    have hc : 0 < cos (π / n + π / n) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have z := (mul_pos (mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) hs) hs) hc).trans_eq d.symm
    intro h
    unfold IsNonObtuseVertex at h
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at h z
    linarith
  unfold nonObtuseCount
  simp [bad]

lemma reg_long (hn : 5 ≤ n) (hx : x ≠ g) (o : Bool) (hd : n ≤ 2 * D o x g)
    (h : Good (regularPolygon n) g x o) : False := by
  have H := reg_convex hn
  let a := step (!o) g
  have ha : step o a = g := step_inv o g
  have d := ds o x a (by rw [ha]; exact hx.symm)
  rw [ha] at d
  have ne : a ≠ x := by
    intro e
    rw [e,(d0 _ _ _).mpr rfl] at d
    omega
  have hpos := h a ne (by omega)
  rw [ha] at hpos
  have hdot : dot2 (regularPolygon n a - regularPolygon n x)
      (regularPolygon n g - regularPolygon n a) =
      4 * sin ((D o x a : ℝ) * (π/n)) * sin (π/n) * cos ((D o x g : ℝ) * (π/n)) := by
    rw [d,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    cases o
    · have e : nextIdx g = a := rfl
      have u := reg_dot g a x
      have w := half_step H.1 g
      rw [e] at w
      rw [w,add_comm (π / n)] at u
      change _ = 4 * sin (halfArc a x) * sin (π/n) * cos (halfArc a x + π/n)
      rw [mul_right_comm (4 : ℝ) (sin _),← u]
      simp only [dot2,Prod.fst_sub,Prod.snd_sub]
      ring
    · have u := reg_dot x a g
      have w := half_step H.1 a
      change nextIdx a = g at ha
      rw [ha] at w
      rw [w] at u
      exact u
  rw [hdot] at hpos
  have b : 0 < (D o x a : ℝ) * (π/n) ∧ (D o x a : ℝ) * (π/n) < π := by
    cases o
    · exact half_bounds a x ne.symm
    · exact half_bounds x a ne
  have c := half_bounds g (nextIdx g) (ns H.1 g)
  rw [half_step H.1] at c
  have hg : (D o x g : ℝ) * (π/n) < π := by
    cases o
    · exact (half_bounds g x hx).2
    · exact (half_bounds x g hx.symm).2
  have ge : π / 2 ≤ (D o x g : ℝ) * (π/n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have m : (n : ℝ) ≤ 2 * (D o x g : ℝ) := by exact_mod_cast hd
    rw [← mul_div_assoc,le_div_iff₀ hn']
    linarith [mul_le_mul_of_nonneg_right m pi_pos.le]
  have q := cos_nonpos_of_pi_div_two_le_of_le ge (by linarith [pi_pos])
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi b.1 b.2))
      (sin_pos_of_pos_of_lt_pi c.1 c.2)).le q)

lemma classification : type_of% @OMA.S_mo_282234.main := by
  refine ⟨?_,fun _ _ H _ _ hx => criterion H hx,?_⟩
  · intro n v H
    refine ⟨⟨?_,?_⟩,enough H⟩
    · rintro ⟨g,x,k,h⟩
      exact needed H h
    · intro hc
      obtain ⟨g,x,k,_,hk⟩ := enough H hc
      exact ⟨g,x,k,hk⟩
  · intro n hn
    have H := reg_convex hn
    refine ⟨H,reg_obtuse hn,?_⟩
    intro g x hk
    have hx : x ≠ g := by
      obtain ⟨_,d,_,hd,h0,_⟩ := hk
      rw [← h0 (by decide)]
      exact hd _
    have := dr true x g hx
    by_cases h : n ≤ 2 * D true x g
    · exact reg_long hn hx true h (one_good H hk true)
    · exact reg_long hn hx false (by rw [show D false x g = D true g x by rfl]; omega)
        (one_good H hk false)

end
end Herd

theorem OMA.solution : type_of% @OMA.S_mo_282234.main := Herd.classification
