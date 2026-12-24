import OMAStatements.S_mo_244236

open scoped BigOperators

namespace OMA.NR
open OMA.S_mo_244236

variable {V : Type*} [Fintype V] [DecidableEq V]

def unitAt (i : V) : V → ℕ := fun j => if j = i then 1 else 0

def mass (w r : V → ℕ) : ℕ := ∑ j, r j * w j

lemma mass_add (w r s : V → ℕ) : mass w (r+s) = mass w r + mass w s := by
  simp [mass, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma mass_unit (w : V → ℕ) (i : V) : mass w (unitAt i) = w i := by
  simp [mass, unitAt, ite_mul]

lemma mass_bound (w r : V → ℕ) (i : V) : r i * w i ≤ mass w r := by
  exact Finset.single_le_sum (f := fun j => r j * w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma mass_pick {w r : V → ℕ} (h : 0 < mass w r) : ∃ i, 0 < r i := by
  by_contra! hn
  have hz : r = 0 := funext fun i => Nat.eq_zero_of_le_zero (hn i)
  simp [hz, mass] at h

lemma mass_zero {w r : V → ℕ} (hw : ∀ i, 0 < w i) (h : mass w r = 0) : r = 0 := by
  funext i
  have hb := mass_bound w r i
  rw [h, Nat.le_zero, Nat.mul_eq_zero] at hb
  exact hb.resolve_right (hw i).ne'

def peel (r : V → ℕ) (i : V) : V → ℕ := fun j => r j - unitAt i j

lemma peel_add {r : V → ℕ} {i : V} (hi : 0 < r i) : r = unitAt i + peel r i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [peel, unitAt]
    omega
  · simp [peel, unitAt, h]

lemma peel_le (r : V → ℕ) (i j : V) : peel r i j ≤ r j := Nat.sub_le ..

lemma forceUnit {w r : V → ℕ} {i : V} (hw : ∀ a, 0 < w a) (hi : 0 < r i) (hm : mass w r = w i) : r = unitAt i := by
  have he := peel_add hi
  have h := congrArg (mass w) he
  rw [mass_add, mass_unit, hm] at h
  rw [he, mass_zero hw (by omega : mass w (peel r i) = 0), add_zero]

-- The bipartite multiplication graph has a positive integral weight vector of eigenvalue 2.
structure Weighted (V : Type*) [Fintype V] where
  w : V → ℕ
  A : V → V → ℕ
  sym : ∀ i j, A i j = A j i
  pos : ∀ i, 0 < w i
  balance : ∀ i, mass w (A i) = 2 * w i

variable (G : Weighted V)

def rowOf (L : List V) : V → ℕ := (L.map unitAt).sum

@[simp] lemma rowOf_nil : rowOf ([] : List V) = 0 := rfl
@[simp] lemma rowOf_cons (i : V) (L : List V) : rowOf (i :: L) = unitAt i + rowOf L := rfl

lemma rowOf_pos (L : List V) (j : V) : 0 < rowOf L j ↔ j ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : j = a <;> simp [unitAt, Pi.add_apply, h, ih]

lemma edge {i j : V} {L : List V} (h : G.A i = rowOf L) (hj : j ∈ L) : 0 < G.A i j := by
  rw [h]; exact (rowOf_pos ..).2 hj

lemma row_closed {i : V} {L T : List V} (h : G.A i = rowOf L) (ht : ∀ j ∈ L, j ∈ T) :
    ∀ j, 0 < G.A i j → j ∈ T := by
  intro j hj
  exact ht j ((rowOf_pos ..).1 (h ▸ hj))

lemma diff_of_row {i k j : V} {L : List V} (h : G.A i = rowOf L) (hk : 0 < G.A k j) (hj : j ∉ L) : i ≠ k := by
  rintro rfl
  exact hj (row_closed G h (fun _ hmem => hmem) j hk)

lemma edge_bound {i j : V} (h : 0 < G.A i j) : G.w i ≤ 2 * G.w j := by
  have hu := mass_bound G.w (G.A j) i
  rw [G.balance, ← G.sym i j] at hu
  exact le_trans (by nlinarith [G.pos i]) hu

lemma leaf {i j : V} (h : G.A i j = 1) (hw : 2 * G.w i = G.w j) : G.A i = rowOf [j] := by
  simpa using forceUnit G.pos (show 0 < G.A i j by omega) ((G.balance i).trans hw)

lemma rem_simple {i p : V} (hp : G.A i p = 1) (hw : 2 * G.w i - G.w p < 2 * G.w i) :
    ∀ j, peel (G.A i) p j ≤ 1 := by
  intro j
  by_cases he : j = p
  · simp [he, peel, unitAt, hp]
  · have hm := congrArg (mass G.w) (peel_add (show 0 < G.A i p by omega))
    rw [G.balance, mass_add, mass_unit] at hm
    have hj := mass_bound G.w (peel (G.A i) p) j
    have hk := mass_bound G.w (G.A j) i
    rw [G.balance, ← G.sym i j] at hk
    simp [peel, unitAt, he] at hj ⊢
    by_contra! hb
    have h1 : G.w i ≤ G.w j := by nlinarith [G.pos i]
    have h2 : 2 * G.w j ≤ mass G.w (peel (G.A i) p) := by nlinarith [G.pos j]
    omega

lemma light_two {r : V → ℕ} {L : ℕ}
    (hb : ∀ j, 0 < r j → L ≤ G.w j) (hs : ∀ j, r j ≤ 1)
    (hm : 0 < mass G.w r) (hu : mass G.w r < 3 * L) :
    (∃ a, r = unitAt a) ∨ (∃ a b, a ≠ b ∧ r = unitAt a + unitAt b) := by
  obtain ⟨a, ha⟩ := mass_pick hm
  have he := peel_add ha
  have hma := congrArg (mass G.w) he
  rw [mass_add, mass_unit] at hma
  by_cases hz : mass G.w (peel r a) = 0
  · exact Or.inl ⟨a, by rw [he, mass_zero G.pos hz, add_zero]⟩
  · obtain ⟨b, hb'⟩ := mass_pick (Nat.pos_of_ne_zero hz)
    have hab : a ≠ b := by
      rintro rfl
      have := hs a
      simp [peel, unitAt] at hb'
      omega
    have hf := peel_add hb'
    have hmb := congrArg (mass G.w) hf
    rw [mass_add, mass_unit] at hmb
    have hal := hb a ha
    have hbl := hb b (lt_of_lt_of_le hb' (peel_le ..))
    have hz' : mass G.w (peel (peel r a) b) = 0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := mass_pick (Nat.pos_of_ne_zero hne)
      have hcl := hb c (lt_of_lt_of_le hc (le_trans (peel_le ..) (peel_le ..)))
      have hmc := mass_bound G.w (peel (peel r a) b) c
      have : G.w c ≤ peel (peel r a) b c * G.w c := by nlinarith [G.pos c]
      omega
    exact Or.inr ⟨a, b, hab, by rw [he, hf, mass_zero G.pos hz', add_zero]⟩

lemma edge_gap {i j : V} (h : 0 < G.A i j) (hw : G.w i < 2 * G.w j) :
    2 * G.w i ≤ 3 * G.w j := by
  have he := peel_add (show 0 < G.A j i by rwa [← G.sym i j])
  have hm := congrArg (mass G.w) he
  rw [G.balance, mass_add, mass_unit] at hm
  obtain ⟨k, hk⟩ := mass_pick (show 0 < mass G.w (peel (G.A j) i) by omega)
  have hb := edge_bound G (lt_of_lt_of_le hk (peel_le ..))
  have hq := mass_bound G.w (peel (G.A j) i) k
  have : G.w k ≤ peel (G.A j) i k * G.w k := by nlinarith [G.pos k]
  omega

lemma branch {i p : V} {L : ℕ} (hp : G.A i p = 1) (hl : 2 * L ≤ G.w i + 1)
    (hmin : G.w p < 2 * G.w i) (hmax : 2 * G.w i - G.w p < 3 * L) :
    (∃ a, a ≠ p ∧ G.A a i = 1 ∧ G.w a = 2 * G.w i - G.w p ∧ G.A i = rowOf [p,a]) ∨
    (∃ a b, a ≠ p ∧ b ≠ p ∧ a ≠ b ∧ G.A a i = 1 ∧ G.A b i = 1 ∧ L ≤ G.w a ∧
      G.w a ≤ G.w b ∧ G.w a + G.w b = 2 * G.w i - G.w p ∧ G.A i = rowOf [p,a,b]) := by
  have hh := peel_add (show 0 < G.A i p by omega)
  have hm := congrArg (mass G.w) hh
  rw [G.balance, mass_add, mass_unit] at hm
  have hn : peel (G.A i) p p = 0 := by simp [peel, unitAt, hp]
  have hb : ∀ j, 0 < peel (G.A i) p j → L ≤ G.w j := by
    intro j hj
    have := edge_bound G (lt_of_lt_of_le hj (peel_le ..))
    omega
  rcases light_two G hb (rem_simple G hp (by have := G.pos p; omega)) (by omega) (by omega) with
    ⟨a, ha⟩ | ⟨a, b, hab, he⟩
  · have hrs : G.A i = unitAt p + unitAt a := hh.trans (congrArg _ ha)
    have hpa : a ≠ p := by rintro rfl; simp [ha, unitAt] at hn
    have hma := congrArg (mass G.w) ha
    rw [mass_unit] at hma
    exact Or.inl ⟨a, hpa, by rw [G.sym a i, hrs]; simp [Pi.add_apply, unitAt, hpa], by omega, by simpa using hrs⟩
  · have hpa : a ≠ p := by rintro rfl; simp [he, Pi.add_apply, unitAt] at hn
    have hpb : b ≠ p := by rintro rfl; simp [he, Pi.add_apply, unitAt, hab.symm] at hn
    have hrs : G.A i = unitAt p + (unitAt a + unitAt b) := hh.trans (congrArg _ he)
    have hma := congrArg (mass G.w) he
    rw [mass_add, mass_unit, mass_unit] at hma
    have h1 : G.A a i = 1 := by rw [G.sym a i, hrs]; simp [Pi.add_apply, unitAt, hpa, hab]
    have h2 : G.A b i = 1 := by rw [G.sym b i, hrs]; simp [Pi.add_apply, unitAt, hpb, hab.symm]
    have hla := hb a (by simp [he, Pi.add_apply, unitAt])
    have hlb := hb b (by simp [he, Pi.add_apply, unitAt, hab.symm])
    by_cases hsort : G.w a ≤ G.w b
    · exact Or.inr ⟨a,b,hpa,hpb,hab,h1,h2,hla,hsort,by omega,by simpa using hrs⟩
    · exact Or.inr ⟨b,a,hpb,hpa,hab.symm,h2,h1,hlb,by omega,by omega,
        by simpa [add_comm (unitAt b) (unitAt a)] using hrs⟩

lemma onlyOne {i p : V} {L : ℕ} (hp : G.A i p = 1) (hl : 2 * L ≤ G.w i + 1)
    (hmin : G.w p < 2 * G.w i) (hmax : 2 * G.w i - G.w p < 2 * L) :
    ∃ a, a ≠ p ∧ G.A a i = 1 ∧ G.w a = 2 * G.w i - G.w p ∧ G.A i = rowOf [p,a] := by
  rcases branch G hp hl hmin (by omega) with h | ⟨a,b,_,_,_,_,_,ha,hb,hwt,_⟩
  · exact h
  · omega

lemma no_rise {i p : V} (hd : 7 ≤ G.w i) (hs : G.w p + 1 = G.w i) (hp : G.A i p = 1) : False := by
  have next : ∀ {j q}, 7 ≤ G.w j → G.w q + 1 = G.w j → G.A j q = 1 →
      ∃ k, G.A k j = 1 ∧ G.w k = G.w j + 1 := by
    intro j q h7 hq hj
    let L := (G.w j + 1) / 2
    rcases branch G (L := L) hj (by dsimp [L]; omega) (by omega) (by dsimp [L]; omega) with
      ⟨k, _, hk, hw, _⟩ | ⟨a, b, _, _, _, ha, hb, hla, hlb, hsum, _⟩
    · exact ⟨k, hk, by omega⟩
    · have hga := edge_bound G (show 0 < G.A j a by rw [G.sym j a, ha]; decide)
      have hgb := edge_bound G (show 0 < G.A j b by rw [G.sym j b, hb]; decide)
      have hgapA : G.w j < 2 * G.w a → 2 * G.w j ≤ 3 * G.w a :=
        edge_gap G (show 0 < G.A j a by rw [G.sym j a, ha]; decide)
      have hgapB : G.w j < 2 * G.w b → 2 * G.w j ≤ 3 * G.w b :=
        edge_gap G (show 0 < G.A j b by rw [G.sym j b, hb]; decide)
      omega
  have h : ∀ n : ℕ, ∃ j q, G.w i + n = G.w j ∧ G.w q + 1 = G.w j ∧ G.A j q = 1 := by
    intro n
    induction n with
    | zero => exact ⟨i, p, Nat.add_zero _, hs, hp⟩
    | succ n ih =>
      obtain ⟨j, q, h1, h2, h3⟩ := ih
      obtain ⟨k, hk, hw⟩ := next (by omega) h2 h3
      exact ⟨k, j, by omega, hw.symm, hk⟩
  obtain ⟨j, _, hj, _, _⟩ := h (∑ k, G.w k)
  have hb : G.w j ≤ ∑ k, G.w k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

abbrev PairStep (i j : V) : Prop := ∃ t, 0 < G.A i t ∧ 0 < G.A j t
abbrev Reach (i j : V) : Prop := Relation.ReflTransGen (PairStep G) i j

lemma step {p i j t : V} (hi : Reach G p i) (h1 : 0 < G.A i t) (h2 : 0 < G.A j t) : Reach G p j :=
  hi.tail ⟨t, h1, h2⟩

lemma reach_layout {r : V} {E O : List V} (hr : r ∈ E)
    (hE : ∀ i ∈ E, ∀ j, 0 < G.A i j → j ∈ O)
    (hO : ∀ i ∈ O, ∀ j, 0 < G.A i j → j ∈ E)
    (hR : ∀ i ∈ E, Reach G r i) : ∀ v, v ∈ E ↔ Reach G r v := by
  intro v
  refine ⟨hR v, ?_⟩
  intro h
  induction h with
  | refl => exact hr
  | @tail i j _ hj ih =>
    obtain ⟨t, hi, h₂⟩ := hj
    exact hO t (hE i ih t hi) j (by rwa [G.sym t j])

def Pattern (r : V) (ws : List ℕ) : Prop :=
  ∃ E : List V, E.Nodup ∧ (∀ z, z ∈ E ↔ Reach G r z) ∧ E.map G.w = ws

lemma shape6 {r p a u v : V} (dr : G.w r = 1) (da : G.w a = 3) (du : G.w u = 2) (dv : G.w v = 2)
    (hr : G.A r = rowOf [p]) (hp : G.A p = rowOf [r,a]) (ha : G.A a = rowOf [p,u,v])
    (hup : u ≠ p) (hvp : v ≠ p) (huv : u ≠ v) (hua : G.A u a = 1) (hva : G.A v a = 1) :
    Pattern G r [1,1,1,3] := by
  obtain ⟨g, _, hgu, dg, hu⟩ := onlyOne G (L := 1) hua (by omega) (by omega) (by omega)
  obtain ⟨h, _, hhv, dh, hv⟩ := onlyOne G (L := 1) hva (by omega) (by omega) (by omega)
  have dg' : G.w g = 1 := by omega
  have dh' : G.w h = 1 := by omega
  have hg := leaf G hgu (by omega)
  have hh := leaf G hhv (by omega)
  have hrg := diff_of_row G hr (edge G hg (show u ∈ [u] by simp)) (by simpa using hup)
  have hrh := diff_of_row G hr (edge G hh (show v ∈ [v] by simp)) (by simpa using hvp)
  have hgh := (diff_of_row G hh (edge G hg (show u ∈ [u] by simp)) (by simpa using huv)).symm
  have hra : r ≠ a := by intro he; rw [he] at dr; omega
  have hga : g ≠ a := by intro he; rw [he] at dg'; omega
  have hha : h ≠ a := by intro he; rw [he] at dh'; omega
  refine ⟨[r,g,h,a], by simp [hrg, hrh, hra, hgh, hga, hha], ?_, by simp [dr,dg',dh',da]⟩
  apply reach_layout G (O := [p,u,v]) (by simp)
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · have reach_a : Reach G r a := step G (t := p) .refl (edge G hr (by simp)) (edge G ha (by simp))
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact .refl
    · exact step G (t := u) reach_a (edge G ha (by simp)) (edge G hg (by simp))
    · exact step G (t := v) reach_a (edge G ha (by simp)) (edge G hh (by simp))
    · exact reach_a

lemma shape7 {r p a b t c : V} (dr : G.w r = 1) (dp : G.w p = 2) (da : G.w a = 3)
    (db : G.w b = 4) (dt : G.w t = 2) (dc : G.w c = 3)
    (hr : G.A r = rowOf [p]) (hp : G.A p = rowOf [r,a]) (ha : G.A a = rowOf [p,b])
    (hb : G.A b = rowOf [a,t,c]) (hca : c ≠ a) (htb : G.A t b = 1) (hcb : G.A c b = 1) :
    Pattern G r [1,1,2,3,3] := by
  obtain ⟨v, _, hvc, dv, hc⟩ := onlyOne G (L := 2) hcb (by omega) (by omega) (by omega)
  obtain ⟨g, _, hgv, dg, hv⟩ := onlyOne G (L := 1) hvc (by omega) (by omega) (by omega)
  have dv' : G.w v = 2 := by omega
  have dg' : G.w g = 1 := by omega
  have hg := leaf G hgv (by omega)
  have ht := leaf G htb (by omega)
  have hcr : c ≠ r := by intro he; rw [he] at dc; omega
  have hpv : p ≠ v := diff_of_row G hp (by omega : 0 < G.A v c) (by simp [hcr,hca])
  have hrg := diff_of_row G hr (by omega : 0 < G.A g v) (by simpa using hpv.symm)
  refine ⟨[r,g,t,a,c], ?_, ?_, by simp [dr,dg',dt,da,dc]⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | exact hrg | exact hca.symm | (intro he; have := congrArg G.w he; omega)
  apply reach_layout G (O := [p,b,v]) (by simp)
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · have Ra : Reach G r a := step G (t := p) .refl (edge G hr (by simp)) (edge G ha (by simp))
    have Rc : Reach G r c := step G (t := b) Ra (edge G ha (by simp)) (edge G hc (by simp))
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact step G (t := v) Rc (edge G hc (by simp)) (edge G hg (by simp))
    · exact step G (t := b) Ra (edge G ha (by simp)) (edge G ht (by simp))
    · exact Ra
    · exact Rc

lemma shape8 {r p a b c h u v : V} (dr : G.w r = 1) (dp : G.w p = 2) (da : G.w a = 3)
    (db : G.w b = 4) (dc : G.w c = 5) (dh : G.w h = 6) (du : G.w u = 3) (dv : G.w v = 4)
    (hr : G.A r = rowOf [p]) (hp : G.A p = rowOf [r,a]) (ha : G.A a = rowOf [p,b])
    (hb : G.A b = rowOf [a,c]) (hc : G.A c = rowOf [b,h]) (hh : G.A h = rowOf [c,u,v])
    (huh : G.A u h = 1) (hvh : G.A v h = 1) : Pattern G r [1,3,3,4,5] := by
  obtain ⟨z, _, hzv, dz, hv⟩ := onlyOne G (L := 2) hvh (by omega) (by omega) (by omega)
  have hz := leaf G hzv (by omega)
  have hu := leaf G huh (by omega)
  have hhp : h ≠ p := by intro he; rw [he] at dh; omega
  have hhb : h ≠ b := by intro he; rw [he] at dh; omega
  have hau := diff_of_row G ha (by omega : 0 < G.A u h) (by simp [hhp,hhb])
  refine ⟨[r,a,u,v,c], ?_, ?_, by simp [dr,da,du,dv,dc]⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | exact hau | (intro he; have := congrArg G.w he; omega)
  apply reach_layout G (O := [p,b,h,z]) (by simp)
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals apply row_closed G (by assumption) ; simp
  · have Ra : Reach G r a := step G (t := p) .refl (edge G hr (by simp)) (edge G ha (by simp))
    have Rc : Reach G r c := step G (t := b) Ra (edge G ha (by simp)) (edge G hc (by simp))
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact Ra
    · exact step G (t := h) Rc (edge G hc (by simp)) (edge G hu (by simp))
    · exact step G (t := h) Rc (edge G hc (by simp)) (edge G hv (by simp))
    · exact Rc

set_option maxHeartbeats 1000000 in
lemma classify {r p a : V} (dr : G.w r = 1) (dp : G.w p = 2) (da : G.w a = 3)
    (hr : G.A r = rowOf [p]) (hp : G.A p = rowOf [r,a]) (hap : G.A a p = 1) :
    Pattern G r [1,1,1,3] ∨ Pattern G r [1,1,2,3,3] ∨ Pattern G r [1,3,3,4,5] := by
  rcases branch G (L := 2) hap (by omega) (by omega) (by omega) with
    ⟨b, _, hba, db, ha⟩ | ⟨u,v,hup,hvp,huv,hua,hva,du,dv,hs,ha⟩
  · have db' : G.w b = 4 := by omega
    rcases branch G (L := 2) hba (by omega) (by omega) (by omega) with
      ⟨c, _, hcb, dc, hb⟩ | ⟨t,c,_,hca,_,htb,hcb,dt,dc,hs,hb⟩
    · have dc' : G.w c = 5 := by omega
      have next6 : ∃ h, h ≠ b ∧ G.A h c = 1 ∧ G.w h = 2 * G.w c - G.w b ∧ G.A c = rowOf [b,h] := by
        rcases branch G (L := 3) hcb (by omega) (by omega) (by omega) with ht | ⟨u,v,_,_,_,hu,_,du,dv,hs,_⟩
        · exact ht
        · have hg := edge_gap G (show 0 < G.A c u by rw [G.sym c u,hu]; decide) (by omega)
          omega
      obtain ⟨h, _, hhc, dh, hc⟩ := next6
      have dh' : G.w h = 6 := by omega
      rcases branch G (L := 3) hhc (by omega) (by omega) (by omega) with
        ⟨j,_,hj,dj,_⟩ | ⟨u,v,_,_,_,huh,hvh,du,dv,hs,hh⟩
      · exact False.elim (no_rise G (by omega) (by omega) hj)
      · exact Or.inr (Or.inr (shape8 G dr dp da db' dc' dh' (by omega) (by omega) hr hp ha hb hc hh huh hvh))
    · exact Or.inr (Or.inl (shape7 G dr dp da db' (by omega) (by omega) hr hp ha hb hca htb hcb))
  · exact Or.inl (shape6 G dr da (by omega) (by omega) hr hp ha hup hvp huv hua hva)

variable {B : Type*} [Fintype B] [DecidableEq B]

structure Fusion (B : Type*) [Fintype B] [DecidableEq B] where
  e : B
  s : B → B
  N : B → B → B → ℕ
  d : B → ℕ
  inv : Function.Involutive s
  lu : ∀ i j, N e i j = if i = j then 1 else 0
  ru : ∀ i j, N i e j = if i = j then 1 else 0
  counit : ∀ i j, N (s i) j e = if i = j then 1 else 0
  reci : ∀ i j k, N i j k = N (s i) k j ∧ N i j k = N k (s j) i
  assoc : ∀ i j k t, (∑ u, N i j u * N u k t) = (∑ u, N j k u * N i u t)
  de : d e = 1
  dp : ∀ i, 0 < d i
  ds : ∀ i, d (s i) = d i
  dim : ∀ i j, mass d (N i j) = d i * d j

variable (F : Fusion B)

lemma anti (i j k : B) : F.N i j k = F.N (F.s j) (F.s i) (F.s k) := by
  rw [(F.reci i j k).1, (F.reci (F.s i) k j).2, (F.reci j (F.s k) (F.s i)).1]

lemma dual_e : F.s F.e = F.e := by
  have h := F.counit F.e F.e
  by_contra hn
  simp [F.ru, hn] at h

lemma prod_assoc (i j k t : B) :
    (∃ u, 0 < F.N i j u ∧ 0 < F.N u k t) ↔ (∃ u, 0 < F.N j k u ∧ 0 < F.N i u t) := by
  simpa only [Finset.sum_pos_iff, Finset.mem_univ, true_and, Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero, not_or] using
    iff_of_eq (congrArg (fun n : ℕ => 0 < n) (F.assoc i j k t))

abbrev Gen (a i : B) : Prop := Relation.ReflTransGen (fun j k => 0 < F.N a j k) F.e i

lemma gen_mul {a i j k : B} (hi : Gen F a i) (hj : Gen F a j) (h : 0 < F.N i j k) : Gen F a k := by
  induction hi generalizing k with
  | refl =>
    rw [F.lu] at h
    by_cases h' : j = k
    · simpa [h'] using hj
    · simp [h'] at h
  | @tail i i' _ hs ih =>
    obtain ⟨u, hu, hk⟩ := (prod_assoc F a i j k).1 ⟨i', hs, h⟩
    exact (ih hu).tail hk

lemma gen_dual {a i : B} (ha : F.s a = a) (hi : Gen F a i) : Gen F a (F.s i) := by
  have hgen : Gen F a a := Relation.ReflTransGen.single (by simp [F.ru])
  induction hi with
  | refl => rw [dual_e]
  | @tail i j _ hs ih =>
    rw [anti F, ha] at hs
    exact gen_mul F ih hgen hs

abbrev genSet (a : B) [DecidablePred (Gen F a)] : Finset B := Finset.univ.filter (Gen F a)

lemma gen_subring (a : B) (ha : F.s a = a) [DecidablePred (Gen F a)] :
    IsFusionSubring F.e F.s F.N (genSet F a) := by
  simp only [IsFusionSubring, genSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨.refl, fun i hi => gen_dual F ha hi, fun i j k hi hj hk => gen_mul F hi hj hk⟩

lemma self_prod_dual (x : B) (i : B) : F.N x (F.s x) i = F.N x (F.s x) (F.s i) := by
  nth_rw 1 [anti F x (F.s x) i]
  rw [F.inv]

lemma self_prod_one (x : B) : F.N x (F.s x) F.e = 1 := by
  simpa [F.inv x] using F.counit (F.s x) (F.s x)

lemma a_selfdual (x a : B) (ha : F.N x (F.s x) = unitAt F.e + unitAt a) (hd : F.d a = 3) : F.s a = a := by
  have h := self_prod_dual F x a
  have he : a ≠ F.e := by intro he; rw [he,F.de] at hd; omega
  have he' : F.s a ≠ F.e := by intro he; have hw := F.ds a; rw [he, F.de, hd] at hw; omega
  simp only [ha, Pi.add_apply, unitAt, if_neg he, if_neg he', zero_add] at h
  by_contra hn
  simp [hn] at h

lemma initial (x : B) (hx : F.d x = 2)
    (hn : ¬ ∃ g, F.d g = 1 ∧ g ≠ F.e ∧ BasisProductEq F.N g x x) :
    ∃ a, F.d a = 3 ∧ F.N x (F.s x) = unitAt F.e + unitAt a := by
  let r := F.N x (F.s x)
  have he : r F.e = 1 := self_prod_one F x
  have h := peel_add (show 0 < r F.e by omega)
  have hm : mass F.d r = 4 := by dsimp [r]; rw [F.dim, F.ds, hx]
  have hp := congrArg (mass F.d) h
  rw [mass_add, mass_unit, hm, F.de] at hp
  have hl : ∀ i, 0 < peel r F.e i → 2 ≤ F.d i := by
    intro i hi
    have hie : i ≠ F.e := by rintro rfl; simp [peel, unitAt, he] at hi
    by_contra! hb
    have hd : F.d i = 1 := by have := F.dp i; omega
    apply hn
    refine ⟨i, hd, hie, ?_⟩
    have ha : 0 < F.N i x x := by
      have hh : 0 < F.N x (F.s x) i := lt_of_lt_of_le hi (peel_le ..)
      rwa [(F.reci x (F.s x) i).2, F.inv] at hh
    exact congrFun (forceUnit F.dp ha (by rw [F.dim, hd, one_mul]))
  obtain ⟨a, ha⟩ := mass_pick (show 0 < mass F.d (peel r F.e) by omega)
  have ha' := peel_add ha
  have hs := congrArg (mass F.d) ha'
  rw [mass_add, mass_unit] at hs
  have hda := hl a ha
  have hz : mass F.d (peel (peel r F.e) a) = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := mass_pick (Nat.pos_of_ne_zero hne)
    have hdb := hl b (lt_of_lt_of_le hb (peel_le ..))
    have hbb := mass_bound F.d (peel (peel r F.e) a) b
    have : F.d b ≤ peel (peel r F.e) a b * F.d b := by nlinarith [F.dp b]
    omega
  exact ⟨a, by omega, by rw [show F.N x (F.s x) = r from rfl, h, ha', mass_zero F.dp hz, add_zero]⟩

def graph (x : B) (hx : F.d x = 2) : Weighted (B ⊕ B) where
  w := Sum.elim F.d F.d
  A := fun i j => match i, j with
    | .inl a, .inr b => F.N (F.s x) a b
    | .inr b, .inl a => F.N (F.s x) a b
    | _, _ => 0
  sym := by intro i j; cases i <;> cases j <;> rfl
  pos := by intro i; cases i <;> exact F.dp _
  balance := by
    intro i
    cases i with
    | inl a =>
      simp only [mass, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      change mass F.d (F.N (F.s x) a) = 2 * F.d a
      rw [F.dim, F.ds, hx]
    | inr b =>
      simp only [mass, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      change (∑ j, F.N (F.s x) j b * F.d j) = 2 * F.d b
      calc
        _ = (∑ j, F.N x b j * F.d j) := Finset.sum_congr rfl (fun j _ => by rw [(F.reci (F.s x) j b).1, F.inv])
        _ = _ := by change mass F.d (F.N x b) = _; rw [F.dim, hx]

lemma graph_root (x : B) (hx : F.d x = 2) : (graph F x hx).A (.inl F.e) = rowOf [.inr (F.s x)] := by
  funext j
  cases j with
  | inl a => simp [graph, unitAt]
  | inr b => by_cases hb : b = F.s x <;> simp [graph, F.ru, unitAt, hb, eq_comm]

lemma graph_first (x a : B) (hx : F.d x = 2) (ha : F.N x (F.s x) = unitAt F.e + unitAt a) :
    (graph F x hx).A (.inr (F.s x)) = rowOf [.inl F.e, .inl a] := by
  funext j
  cases j with
  | inl b =>
    change F.N (F.s x) b (F.s x) = _
    rw [(F.reci (F.s x) b (F.s x)).1, F.inv, ha]
    simp [unitAt, Pi.add_apply]
  | inr b => simp [graph, unitAt]

lemma pair_gen (x a i k : B) (hx : F.d x = 2) (ha : F.N x (F.s x) = unitAt F.e + unitAt a) :
    PairStep (graph F x hx) (.inl i) (.inl k) ↔ i = k ∨ 0 < F.N a i k := by
  have hm : (∃ t : B, 0 < F.N (F.s x) i t ∧ 0 < F.N x t k) ↔ i = k ∨ 0 < F.N a i k := by
    rw [← prod_assoc F x (F.s x) i k]
    constructor
    · rintro ⟨u, h1, h2⟩
      by_cases he : u = F.e
      · subst u; rw [F.lu] at h2; left; by_contra hn; simp [hn] at h2
      · by_cases ht : u = a
        · subst u; exact Or.inr h2
        · simp [ha, Pi.add_apply, unitAt, he, ht] at h1
    · rintro (rfl | hk)
      · exact ⟨F.e, by simp [ha, Pi.add_apply, unitAt], by simp [F.lu]⟩
      · exact ⟨a, by simp [ha, Pi.add_apply, unitAt], hk⟩
  rw [← hm]
  constructor
  · rintro ⟨t, hi, hk⟩
    cases t with
    | inl b => exact False.elim ((Nat.lt_irrefl 0) hi)
    | inr b =>
      change 0 < F.N (F.s x) k b at hk
      rw [(F.reci (F.s x) k b).1, F.inv] at hk
      exact ⟨b, hi, hk⟩
  · rintro ⟨b, hi, hk⟩
    refine ⟨.inr b, hi, ?_⟩
    change 0 < F.N (F.s x) k b
    rwa [(F.reci (F.s x) k b).1, F.inv]

lemma graph_reach (x a : B) (hx : F.d x = 2) (ha : F.N x (F.s x) = unitAt F.e + unitAt a) (v : B ⊕ B) :
    Reach (graph F x hx) (.inl F.e) v ↔ ∃ i, v = .inl i ∧ Gen F a i := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨F.e, rfl, .refl⟩
    | @tail i j _ hs ih =>
      obtain ⟨k, rfl, hk⟩ := ih
      cases j with
      | inl j =>
        rcases (pair_gen F x a k j hx ha).1 hs with rfl | hj
        · exact ⟨k, rfl, hk⟩
        · exact ⟨j, rfl, hk.tail hj⟩
      | inr j =>
        obtain ⟨t, h1, h2⟩ := hs
        cases t
        · exact False.elim ((Nat.lt_irrefl 0) h1)
        · exact False.elim ((Nat.lt_irrefl 0) h2)
  · rintro ⟨i, rfl, hi⟩
    induction hi with
    | refl => exact .refl
    | @tail j k _ hk ih => exact ih.tail ((pair_gen F x a j k hx ha).2 (Or.inr hk))

lemma two_units (S : Finset B) (hs : IsFusionSubring F.e F.s F.N S)
    (hc : (S.filter (fun i => F.d i = 1)).card = 2) :
    ∃ g ∈ S, F.d g = 1 ∧ g ≠ F.e ∧ BasisProductEq F.N g g F.e := by
  let T := S.filter (fun i => F.d i = 1)
  have he : F.e ∈ T := Finset.mem_filter.mpr ⟨hs.1, F.de⟩
  have hh : (T.erase F.e).card = 1 := by rw [Finset.card_erase_of_mem he, hc]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hh
  have hgg : g ∈ T.erase F.e := by simp [hg]
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hgg
  obtain ⟨hS, hd⟩ := Finset.mem_filter.mp hmem
  have hge : F.s g ≠ F.e := by
    intro h
    apply hne
    simpa [F.inv g, dual_e F] using congrArg F.s h
  have hgs : F.s g ∈ T.erase F.e := Finset.mem_erase.mpr ⟨hge, Finset.mem_filter.mpr ⟨hs.2.1 g hS, (F.ds g).trans hd⟩⟩
  have hself : F.s g = g := by simpa [hg] using hgs
  have ho : F.N g g F.e = 1 := by simpa [hself] using F.counit g g
  exact ⟨g, hS, hd, hne, congrFun (forceUnit F.dp (by omega : 0 < F.N g g F.e) (by rw [F.dim, F.de, hd]))⟩

lemma unique_two (S : Finset B) (hs : IsFusionSubring F.e F.s F.N S)
    (hc : (S.filter (fun i => F.d i = 2)).card = 1) {g x : B}
    (hg : g ∈ S) (hd : F.d g = 1) (hx : x ∈ S) (hxd : F.d x = 2) : BasisProductEq F.N g x x := by
  have hm : mass F.d (F.N g x) = 2 := by rw [F.dim, hd, hxd]
  obtain ⟨i, hi⟩ := mass_pick (show 0 < mass F.d (F.N g x) by omega)
  have hiS := hs.2.2 g x i hg hx hi
  have hh := mass_bound F.d (F.N g x) i
  have hiD : F.d i ≤ 2 := by nlinarith [F.dp i]
  have hiD' : F.d i = 2 := by
    by_contra h
    have hi1 : F.d i = 1 := by have := F.dp i; omega
    have hp : 0 < F.N (F.s g) i x := by rwa [← (F.reci g x i).1]
    have h := mass_bound F.d (F.N (F.s g) i) x
    rw [F.dim, F.ds, hd, hi1, hxd] at h
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hmemi : i ∈ S.filter (fun i => F.d i = 2) := Finset.mem_filter.mpr ⟨hiS, hiD'⟩
  have hmemx : x ∈ S.filter (fun i => F.d i = 2) := Finset.mem_filter.mpr ⟨hx, hxd⟩
  rw [hj, Finset.mem_singleton] at hmemi hmemx
  have hix := hmemi.trans hmemx.symm
  rw [hix] at hi
  exact congrFun (forceUnit F.dp hi (hm.trans hxd.symm))

lemma profile_count {W : Type*} [DecidableEq W] (w : W → ℕ) (L : List W) (hn : L.Nodup)
    (a : ℕ) : (L.toFinset.filter (fun i => w i = a)).card = ((L.map w).filter (fun i => i = a)).length := by
  have h : (L.filter (fun i => decide (w i = a))).toFinset = L.toFinset.filter (fun i => w i = a) := by
    ext i; simp
  rw [← h, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map]
  rfl

lemma pattern_count (x a : B) (hx : F.d x = 2) (ha : F.N x (F.s x) = unitAt F.e + unitAt a)
    (ds : List ℕ) (hP : Pattern (graph F x hx) (.inl F.e) ds) [DecidablePred (Gen F a)] (n : ℕ) :
    ((genSet F a).filter (fun i => F.d i = n)).card = (ds.filter (fun i => i = n)).length := by
  obtain ⟨L, hL, hr, hw⟩ := hP
  let G := graph F x hx
  let f : B ↪ B ⊕ B := ⟨Sum.inl, Sum.inl_injective⟩
  have he : (((genSet F a).filter (fun i => F.d i = n)).map f) = L.toFinset.filter (fun i => G.w i = n) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, genSet, Finset.mem_univ, true_and, List.mem_toFinset, hr, graph_reach F x a hx ha]
    constructor
    · rintro ⟨b, ⟨hb, hd⟩, rfl⟩
      exact ⟨⟨b, rfl, hb⟩, hd⟩
    · rintro ⟨⟨b, rfl, hb⟩, hd⟩
      exact ⟨b, ⟨hb, hd⟩, rfl⟩
  rw [← Finset.card_map (f := f), he, profile_count G.w L hL, hw]

end OMA.NR

open OMA.NR OMA.S_mo_244236

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_244236.main := by
  intro B _ _ e dual N d h x hx
  rcases h with ⟨hi, hlu, hru, hc, hrec, hA, h1, hd, hs, hm⟩
  let F : Fusion B := ⟨e, dual, N, d, hi, hlu, hru, hc, hrec, hA, h1, hd, hs, fun i j => (hm i j).symm⟩
  by_cases hn : ∃ g, d g = 1 ∧ g ≠ e ∧ BasisProductEq N g x x
  · exact Or.inl hn
  right
  obtain ⟨a, da, ha⟩ := initial F x hx hn
  have ha' := a_selfdual F x a ha da
  let G := graph F x hx
  have h1' : G.w (.inl F.e) = 1 := F.de
  have h2' : G.w (.inr (F.s x)) = 2 := (F.ds x).trans hx
  have h3' : G.w (.inl a) = 3 := da
  have hne : a ≠ F.e := by intro he; rw [he,F.de] at da; omega
  have hp := graph_first F x a hx ha
  have hap : G.A (.inl a) (.inr (F.s x)) = 1 := by
    rw [G.sym]
    change (graph F x hx).A (.inr (F.s x)) (.inl a) = 1
    rw [hp]
    simp [unitAt, Pi.add_apply, hne]
  have P := classify G h1' h2' h3' (graph_root F x hx) hp hap
  classical
  let S := genSet F a
  have hS : IsFusionSubring e dual N S := gen_subring F a ha'
  rcases P with hP | hP | hP
  · right
    refine ⟨S, hS, Or.inl ?_⟩
    intro n
    change (S.filter (fun i => F.d i = n)).card = _
    rw [pattern_count F x a hx ha _ hP]
    by_cases h1n : (1 : ℕ) = n <;> by_cases h3n : (3 : ℕ) = n <;> simp [h1n,h3n] <;> omega
  · left
    have hT : HasType F.d S [(1,2),(2,1),(3,2)] := by
      intro n
      rw [pattern_count F x a hx ha _ hP]
      by_cases h1n : (1 : ℕ) = n <;> by_cases h2n : (2 : ℕ) = n <;> by_cases h3n : (3 : ℕ) = n <;>
        simp [h1n,h2n,h3n] <;> omega
    have hc1 : (S.filter (fun i => F.d i = 1)).card = 2 := by simpa using hT 1
    have hc2 : (S.filter (fun i => F.d i = 2)).card = 1 := by simpa using hT 2
    obtain ⟨g, hg, hdg, hge, hgg⟩ := two_units F S hS hc1
    have hnx : ¬ BasisProductEq N g x x := fun h => hn ⟨g, hdg, hge, h⟩
    exact ⟨S, hS, hT, fun hxS => hnx (unique_two F S hS hc2 hg hdg hxS hx), g, hg, hdg, hge, hgg, hnx⟩
  · right
    refine ⟨S, hS, Or.inr ?_⟩
    intro n
    change (S.filter (fun i => F.d i = n)).card = _
    rw [pattern_count F x a hx ha _ hP]
    by_cases h : n ≤ 5
    · interval_cases n <;> decide
    · have h1n : (1 : ℕ) ≠ n := by omega
      have h3n : (3 : ℕ) ≠ n := by omega
      have h4n : (4 : ℕ) ≠ n := by omega
      have h5n : (5 : ℕ) ≠ n := by omega
      simp [h1n,h3n,h4n,h5n]
