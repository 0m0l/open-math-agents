import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1

/-! The order-23 high minimum degree case of the pentagon classification. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators Classical

abbrev V := Fin 23
abbrev Graph := SimpleGraph V
abbrev Sat (G : Graph) := Maximal (fun B : Graph => B.CliqueFree 3) G
abbrev MinDeg (G : Graph) := ∀ v, 8 ≤ G.degree v
abbrev TriFree (G : Graph) := ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj x z → ¬ G.Adj y z

theorem triangleFree {G : Graph} (h : G.CliqueFree 3) : TriFree G := by
  intro x y z hxy hxz hyz
  exact h {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr (by simp [hxy, hxz, hyz]))

theorem common {G : Graph} (sat : Sat G) (md : MinDeg G) {x y : V}
    (h : ¬ G.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
  by_cases he : x = y
  · subst y
    have hp : 0 < G.degree x := by have := md x; omega
    obtain ⟨z, hz⟩ := (G.degree_pos_iff_exists_adj (v := x)).mp hp
    exact ⟨z, hz, hz⟩
  · obtain ⟨s, hx, hy, hsx, hsy⟩ := SimpleGraph.exists_of_maximal_cliqueFree_not_adj sat he h
    have hc := hsx.2
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨z, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have edge {a : V} (ha : a ∉ ({z} : Finset V)) (hs : G.IsNClique 2 (insert a {z})) :
        G.Adj a z := by
      apply hs.1 (by simp) (by simp)
      simpa using ha
    exact ⟨z, edge hx hsx, edge hy hsy⟩

theorem degreeIndicator (G : Graph) (u : V) :
    (∑ v, if G.Adj u v then (1 : ℕ) else 0) = G.degree u := by
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have h : Finset.univ.filter (G.Adj u) = G.neighborFinset u :=
    Finset.ext fun v => by simp
  rw [h, SimpleGraph.card_neighborFinset_eq_degree]

theorem heavyNeighbor (G : Graph) (md : MinDeg G) {n : ℕ}
    (f : Fin n → V) (w : Fin n → ℕ) (b : ℕ)
    (hb : 23*b < 8*∑ i, w i) :
    ∃ v, b < ∑ i, if G.Adj (f i) v then w i else 0 := by
  by_contra! h
  have upper := Finset.sum_le_card_nsmul univ _ b (fun v _ => h v)
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at upper
  have lower : 8 * ∑ i, w i ≤ (∑ i, ∑ v, if G.Adj (f i) v then w i else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have eq : (∑ v, if G.Adj (f i) v then w i else 0) = w i * G.degree (f i) := by
      rw [← degreeIndicator, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp_all
    rw [eq, Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ (md (f i))
  rw [Finset.sum_comm] at lower
  omega

abbrev MapEdges {n : ℕ} (R : Fin n → Fin n → Prop) (G : Graph) (f : Fin n → V) :=
  ∀ ⦃i j⦄, R i j → G.Adj (f i) (f j)

noncomputable def profile {n : ℕ} (G : Graph) (f : Fin n → V) (x : V) (i : Fin n) :
    Bool := decide (G.Adj (f i) x)

theorem profile_adj {n : ℕ} {G : Graph} {f : Fin n → V}
    {x : V} {i : Fin n} : profile G f x i = true ↔ G.Adj (f i) x := by simp [profile]

def Independent {n : ℕ} (R : Fin n → Fin n → Prop) (s : Fin n → Bool) : Prop :=
  ∀ i j, s i = true → s j = true → ¬ R i j

instance {n : ℕ} {R : Fin n → Fin n → Prop} [DecidableRel R] {s : Fin n → Bool} :
    Decidable (Independent R s) := inferInstanceAs (Decidable (∀ _i _j, _))

theorem independentProfile {n : ℕ} {G : Graph} (tf : TriFree G)
    {R : Fin n → Fin n → Prop} {f : Fin n → V} (h : MapEdges R G f) (v : V) :
    Independent R (profile G f v) := by
  intro i j hi hj hij
  exact tf (SimpleGraph.Adj.symm (profile_adj.mp hi)) (SimpleGraph.Adj.symm (profile_adj.mp hj)) (h hij)

def mass {n : ℕ} (s : Fin n → Bool) (w : Fin n → ℕ) : ℕ :=
  (List.ofFn fun i => if s i then w i else 0).sum

theorem mass_profile {n : ℕ} (G : Graph) (f : Fin n → V)
    (x : V) (w : Fin n → ℕ) :
    mass (profile G f x) w = ∑ i, if G.Adj (f i) x then w i else 0 := by
  simp [mass, profile, List.sum_ofFn]

def Gro (i j : Fin 11) : Prop :=
  let a := i.val
  let b := j.val
  let next := (a % 5 + 1) % 5 = b % 5 ∨ (b % 5 + 1) % 5 = a % 5
  (a < 5 ∧ b < 10 ∧ next) ∨ (b < 5 ∧ a < 10 ∧ next) ∨
    (a = 10 ∧ 5 ≤ b ∧ b < 10) ∨ (b = 10 ∧ 5 ≤ a ∧ a < 10)

instance : DecidableRel Gro := fun _i _j =>
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ _))

def gw (i : Fin 11) : ℕ := if i.val < 5 then 3 else if i.val < 10 then 2 else 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem gro_mass : ∀ s : Fin 11 → Bool, Independent Gro s → mass s gw ≤ 10 := by
  decide +kernel

theorem noGro {G : Graph} (tf : TriFree G) (md : MinDeg G)
    {f : Fin 11 → V} (h : MapEdges Gro G f) : False := by
  obtain ⟨v, hv⟩ := heavyNeighbor G md f gw 10 (by decide +kernel)
  rw [← mass_profile] at hv
  exact (Nat.not_lt_of_ge (gro_mass _ (independentProfile tf h v))) hv

def C6 (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i
instance : DecidableRel C6 := fun _i _j => inferInstanceAs (Decidable (_ ∨ _))

theorem hex_mass : ∀ s : Fin 6 → Bool, Independent C6 s → 2 < mass s (fun _ => 1) →
    (s 0 = true ∧ s 2 = true ∧ s 4 = true) ∨ (s 1 = true ∧ s 3 = true ∧ s 5 = true) := by
  decide +kernel

theorem hexSides {G : Graph} (tf : TriFree G) (md : MinDeg G)
    (f : Fin 6 → V) (h : MapEdges C6 G f) :
    ∃ x, (G.Adj (f 0) x ∧ G.Adj (f 2) x ∧ G.Adj (f 4) x) ∨
      (G.Adj (f 1) x ∧ G.Adj (f 3) x ∧ G.Adj (f 5) x) := by
  obtain ⟨x, hx⟩ := heavyNeighbor G md f (fun _ => 1) 2 (by decide +kernel)
  rw [← mass_profile] at hx
  exact ⟨x, by simpa only [profile_adj] using hex_mass _ (independentProfile tf h x) hx⟩

def frame (i j : Fin 9) : Prop :=
  let a := i.val
  let b := j.val
  let F (a b : ℕ) := (a < 3 ∧ 3 ≤ b ∧ b < 6 ∧ a ≠ b%3) ∨
    (a < 6 ∧ 6 ≤ b ∧ a%3 = b%3)
  F a b ∨ F b a

instance : DecidableRel frame := fun _i _j =>
  inferInstanceAs (Decidable (((_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)) ∨ ((_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _))))

theorem frame_mass : ∀ s : Fin 9 → Bool, Independent frame s → 3 < mass s (fun _ => 1) →
    (s 0 = true ∧ s 3 = true ∧ s 7 = true ∧ s 8 = true) ∨
    (s 1 = true ∧ s 4 = true ∧ s 6 = true ∧ s 8 = true) ∨
    (s 2 = true ∧ s 5 = true ∧ s 6 = true ∧ s 7 = true) := by
  decide +kernel

theorem mapHex {G : Graph} {a b c d e f : V} (h₀ : G.Adj a b) (h₁ : G.Adj b c)
    (h₂ : G.Adj c d) (h₃ : G.Adj d e) (h₄ : G.Adj e f) (h₅ : G.Adj f a) :
    MapEdges C6 G (![a,b,c,d,e,f] : Fin 6 → V) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption

theorem mapFrame {G : Graph} {a b c : Fin 3 → V}
    (h : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hc : ∀ i, G.Adj (a i) (c i) ∧ G.Adj (b i) (c i)) :
    MapEdges frame G (![a 0,a 1,a 2,b 0,b 1,b 2,c 0,c 1,c 2] : Fin 9 → V) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact h _ _ (by decide)
    | exact SimpleGraph.Adj.symm (h _ _ (by decide))
    | exact (hc _).1
    | exact (hc _).2
    | exact SimpleGraph.Adj.symm (hc _).1
    | exact SimpleGraph.Adj.symm (hc _).2

theorem groFromFrame {G : Graph} (tf : TriFree G) (md : MinDeg G)
    (a b c : Fin 3 → V) (x : V)
    (h : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hc : ∀ i, G.Adj (a i) (c i) ∧ G.Adj (b i) (c i))
    (hx : ∀ i, G.Adj (b i) x)
    (h01 : G.Adj (c 0) (c 1)) (h02 : G.Adj (c 0) (c 2)) : False := by
  suffices step : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j ≠ k →
      G.Adj (c 0) (c j) → G.Adj (c 0) (c k) →
      ∀ q, G.Adj (a j) q → G.Adj (b j) q → G.Adj (c k) q → False by
    obtain ⟨q, hq | hq⟩ := hexSides tf md (![a 1,c 1,b 1,a 2,c 2,b 2] : Fin 6 → V)
      (mapHex (hc 1).1 (SimpleGraph.Adj.symm (hc 1).2) (SimpleGraph.Adj.symm (h 2 1 (by decide)))
        (hc 2).1 (SimpleGraph.Adj.symm (hc 2).2) (SimpleGraph.Adj.symm (h 1 2 (by decide))))
    · exact step 1 2 (by decide) (by decide) (by decide) h01 h02 q hq.1 hq.2.1 hq.2.2
    · exact step 2 1 (by decide) (by decide) (by decide) h02 h01 q hq.2.1 hq.2.2 hq.1
  intro j k hj hk hjk e₁ e₂ q qa qb qc
  apply noGro tf md (f := ![a j, b 0, c 0, c k, b k, x, c j, a k, a 0, q, b j])
  have e₃ := (hc 0).2
  have e₀ := (hc 0).1
  have e₄ := (hc j).1
  have e₅ := (hc j).2
  have e₆ := (hc k).1
  have e₇ := (hc k).2
  have e₈ := h j 0 hj
  have e₉ := h j k hjk
  have e₁₀ := h k 0 hk
  have e₁₁ := h k j (Ne.symm hjk)
  have e₁₂ := h 0 j (Ne.symm hj)
  have e₁₃ := h 0 k (Ne.symm hk)
  have e₁₄ := hx 0
  have e₁₅ := hx k
  have e₁₆ := hx j
  intro i l hil
  fin_cases i <;> fin_cases l <;> first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption

/-- The hexagon argument of Łuczak, Polcyn and Reiher, arXiv:2406.10745, Lemma 3.1. -/
theorem noHex {G : Graph} (sat : Sat G) (md : MinDeg G)
    {p q r s t u : V} (epq : G.Adj p q) (eqr : G.Adj q r) (ers : G.Adj r s)
    (est : G.Adj s t) (etu : G.Adj t u) (eup : G.Adj u p) :
    G.Adj p s ∨ G.Adj q t ∨ G.Adj r u := by
  by_contra! hn
  have tf := triangleFree sat.1
  suffices base : ∀ (a b : Fin 3 → V),
      (∀ i j, i ≠ j → G.Adj (a i) (b j)) →
      (∀ i, ¬ G.Adj (a i) (b i)) →
      (∀ i j, i ≠ j → ¬ G.Adj (a i) (a j)) →
      (∀ i j, i ≠ j → ¬ G.Adj (b i) (b j)) →
      (∃ x, ∀ i, G.Adj (b i) x) → False by
    let a : Fin 3 → V := ![p,r,t]
    let b : Fin 3 → V := ![s,u,q]
    have h : ∀ i j, i ≠ j → G.Adj (a i) (b j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption
    have hd : ∀ i, ¬ G.Adj (a i) (b i) := by
      intro i
      fin_cases i
      · exact hn.1
      · exact hn.2.2
      · exact fun he => hn.2.1 (SimpleGraph.Adj.symm he)
    have ha : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j) := by
      intro i j hnij
      have ⟨k, hki, hkj⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
      exact tf (SimpleGraph.Adj.symm (h i k hki)) (SimpleGraph.Adj.symm (h j k hkj))
    have hb : ∀ i j, i ≠ j → ¬ G.Adj (b i) (b j) := by
      intro i j hnij
      have ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
      exact tf (h k i hki) (h k j hkj)
    obtain ⟨x, hx | hx⟩ := hexSides tf md (![p,q,r,s,t,u] : Fin 6 → V)
      (mapHex epq eqr ers est etu eup)
    · apply base b a (fun i j ne => SimpleGraph.Adj.symm (h j i ne.symm)) (fun i he => hd i (SimpleGraph.Adj.symm he)) hb ha
      exact ⟨x, fun i => by fin_cases i; exact hx.1; exact hx.2.1; exact hx.2.2⟩
    · apply base a b h hd ha hb
      exact ⟨x, fun i => by fin_cases i; exact hx.2.1; exact hx.2.2; exact hx.1⟩
  intro a b hab hd ha hb ⟨x, hx⟩
  have ex : ∀ i, ∃ z, G.Adj (a i) z ∧ G.Adj (b i) z := fun i => common sat md (hd i)
  choose c hc using ex
  let f : Fin 9 → V := ![a 0,a 1,a 2,b 0,b 1,b 2,c 0,c 1,c 2]
  obtain ⟨v, hv⟩ := heavyNeighbor G md f (fun _ => 1) 3 (by decide +kernel)
  rw [← mass_profile] at hv
  have hh := frame_mass _ (independentProfile tf (mapFrame hab hc) v) hv
  have hm (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (av : G.Adj (a i) v) (bv : G.Adj (b i) v)
      (cjv : G.Adj (c j) v) (ckv : G.Adj (c k) v) : False := by
    let perm : Fin 3 → Fin 3 := ![i,j,k]
    have hperm : Function.Injective perm := by
      intro l m hlm
      fin_cases l <;> fin_cases m <;> first
        | rfl
        | exact (hij hlm).elim
        | exact (hik hlm).elim
        | exact (hjk hlm).elim
        | exact (hij hlm.symm).elim
        | exact (hik hlm.symm).elim
        | exact (hjk hlm.symm).elim
    let c' : Fin 3 → V := ![v,c j,c k]
    apply groFromFrame tf md (a ∘ perm) (b ∘ perm) c' x
    · exact fun l m hne => hab _ _ (fun he => hne (hperm he))
    · intro l
      fin_cases l
      · exact ⟨av, bv⟩
      · exact hc j
      · exact hc k
    · exact fun l => hx (perm l)
    · exact SimpleGraph.Adj.symm cjv
    · exact SimpleGraph.Adj.symm ckv
  rcases hh with hh | hh | hh
  · exact hm 0 1 2 (by decide) (by decide) (by decide)
      (profile_adj.mp hh.1) (profile_adj.mp hh.2.1) (profile_adj.mp hh.2.2.1) (profile_adj.mp hh.2.2.2)
  · exact hm 1 0 2 (by decide) (by decide) (by decide)
      (profile_adj.mp hh.1) (profile_adj.mp hh.2.1) (profile_adj.mp hh.2.2.1) (profile_adj.mp hh.2.2.2)
  · exact hm 2 0 1 (by decide) (by decide) (by decide)
      (profile_adj.mp hh.1) (profile_adj.mp hh.2.1) (profile_adj.mp hh.2.2.1) (profile_adj.mp hh.2.2.2)

end Erdos23Order23

/- The twin and attachment argument for the Andrásfai graphs. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators Classical

abbrev Ix (k : ℕ) := Fin (3*k+2)

def A_nat (k a b : ℕ) : Prop :=
  (a+k+1 ≤ b ∧ b ≤ a+2*k+1) ∨ (b+k+1 ≤ a ∧ a ≤ b+2*k+1)

instance : DecidableRel (A_nat k) := fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def A (k : ℕ) (i j : Ix k) : Prop := A_nat k i.val j.val
instance : DecidableRel (A k) := fun i j => inferInstanceAs (Decidable (A_nat k i.val j.val))

theorem A_symm {k : ℕ} {i j : Ix k} (h : A k i j) : A k j i := h.symm

theorem A_irrefl {k : ℕ} (i : Ix k) : ¬ A k i i := by
  unfold A A_nat
  omega

theorem rot {k : ℕ} (i j z : Ix k) : A k (i+z) (j+z) ↔ A k i j := by
  unfold A A_nat
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite]
  have hi := i.isLt
  have hj := j.isLt
  have hz := z.isLt
  split <;> split <;> omega

theorem delta {k : ℕ} (i j : Ix k) : A k i j ↔ A k 0 (j-i) := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using (rot i j (-i)).symm

def short (k : ℕ) : Ix k := ⟨k+1, by omega⟩
def far (k : ℕ) : Ix k := ⟨2*k+1, by omega⟩
def twice (k : ℕ) : Ix k := ⟨(2*k+2) % (3*k+2), Nat.mod_lt _ (by omega)⟩

def pred (k : ℕ) : Ix k := ⟨k, by omega⟩

theorem short_far (k : ℕ) : short k + far k = 0 := by
  apply Fin.ext
  simp only [Fin.val_add_eq_ite, short, far, Fin.val_zero]
  split <;> omega

theorem far_far (k : ℕ) : far k + far k = pred k := by
  apply Fin.ext
  simp only [Fin.val_add_eq_ite, far, pred]
  split <;> omega

theorem short_twice (k : ℕ) (hk : 1 ≤ k) : short k + short k = twice k := by
  apply Fin.ext
  simp only [Fin.val_add_eq_ite, short, twice, Nat.mod_eq_of_lt (show 2*k+2 < 3*k+2 by omega)]
  split <;> omega

theorem A_zero {k : ℕ} {i : Ix k} : A k 0 i ↔ (k+1 ≤ i.val ∧ i.val ≤ 2*k+1) := by
  unfold A A_nat
  simp only [Fin.val_zero, Nat.zero_add]
  omega

theorem baseCommon {k : ℕ} {i j : Ix k} (h : ¬ A k i j) :
    ∃ r, A k i r ∧ A k j r := by
  let d := j-i
  have hj : d+i = j := sub_add_cancel j i
  rw [delta, A_zero] at h
  have bd := d.isLt
  have hn : ¬ (k+1 ≤ d.val ∧ d.val ≤ 2*k+1) := h
  have ex : ∃ r, A k 0 r ∧ A k d r := by
    by_cases hd : d.val ≤ k
    · let r : Ix k := ⟨d.val+k+1, by omega⟩
      exact ⟨r, A_zero.mpr (by change k+1 ≤ d.val+k+1 ∧ d.val+k+1 ≤ 2*k+1; omega),
        by change A_nat k d.val (d.val+k+1); unfold A_nat; omega⟩
    · let r : Ix k := ⟨d.val-(k+1), by omega⟩
      refine ⟨r, A_zero.mpr ?_, ?_⟩
      · change k+1 ≤ d.val-(k+1) ∧ d.val-(k+1) ≤ 2*k+1
        omega
      · unfold A A_nat
        dsimp [r]
        omega
  obtain ⟨r, h0, hd⟩ := ex
  refine ⟨r+i, ?_, ?_⟩
  · simpa only [zero_add] using (rot 0 r i).mpr h0
  · simpa only [hj] using (rot d r i).mpr hd

theorem distinguish {k : ℕ} {i j : Ix k} (h : i ≠ j) :
    ∃ r, A k i r ∧ ¬ A k j r := by
  let d := j-i
  have hj : d+i = j := sub_add_cancel j i
  have nz : d.val ≠ 0 := by
    intro he
    have hd : d = 0 := Fin.ext he
    exact h (by simpa [hd] using hj)
  have ex : ∃ r, A k 0 r ∧ ¬ A k d r := by
    by_cases h₁ : d.val ≤ k
    · refine ⟨short k, A_zero.mpr (by simp [short]; omega), ?_⟩
      unfold A A_nat
      dsimp [short]
      omega
    by_cases h₂ : d.val ≤ 2*k+1
    · exact ⟨d, A_zero.mpr (by omega), A_irrefl d⟩
    · refine ⟨far k, A_zero.mpr (by simp [far]; omega), ?_⟩
      have bd := d.isLt
      unfold A A_nat
      dsimp [far]
      omega
  obtain ⟨r, h0, hd⟩ := ex
  refine ⟨r+i, ?_, ?_⟩
  · simpa only [zero_add] using (rot 0 r i).mpr h0
  · simpa only [hj] using fun hh => hd ((rot d r i).mp hh)

theorem reflects {G : Graph} (tf : TriFree G) {k : ℕ} {f : Ix k → V}
    (hf : MapEdges (A k) G f) {i j : Ix k} : G.Adj (f i) (f j) ↔ A k i j := by
  refine ⟨?_, fun h => hf h⟩
  intro hij
  by_contra h
  obtain ⟨r, hir, hjr⟩ := baseCommon h
  exact tf (hf hir).symm (hf hjr).symm hij

theorem seed_inj {G : Graph} (tf : TriFree G) {k : ℕ} {f : Ix k → V}
    (hf : MapEdges (A k) G f) : Function.Injective f := by
  intro i j h
  by_contra he
  obtain ⟨r, hir, hjr⟩ := distinguish he
  exact hjr ((reflects tf hf).mp (h ▸ hf hir))

abbrev Twin {k : ℕ} (G : Graph) (f : Ix k → V) (x : V) (i : Ix k) :=
  ∀ z, G.Adj x (f z) ↔ A k i z

def transSeed {k : ℕ} (f : Ix k → V) (a : Ix k) : Ix k → V := fun i => f (i+a)

theorem transMap {G : Graph} {k : ℕ} {f : Ix k → V}
    (hf : MapEdges (A k) G f) (a : Ix k) : MapEdges (A k) G (transSeed f a) :=
  fun {i j} h => hf ((rot i j a).mpr h)

theorem transTwin {G : Graph} {k : ℕ} {f : Ix k → V} {x : V} {i a : Ix k}
    (h : Twin G f x (i+a)) : Twin G (transSeed f a) x i :=
  fun j => (h (j+a)).trans (rot i j a)

theorem untransTwin {G : Graph} {k : ℕ} {f : Ix k → V} {x : V} {i a : Ix k}
    (h : Twin G (transSeed f a) x i) : Twin G f x (i+a) := by
  intro j
  have he := (h (j-a)).trans (rot i (j-a) a).symm
  simpa only [transSeed, sub_add_cancel] using he

theorem midOfPath {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ}
    {f : Ix k → V} (hf : MapEdges (A k) G f) {i j p q s : Ix k}
    (hij : A k i j) {x y r : V} (tx : Twin G f x i) (ty : Twin G f y j)
    (_hxy : ¬ G.Adj x y) (hx : G.Adj x r) (hy : G.Adj y r)
    (hip : A k i p) (hpq : A k p q) (hqs : A k q s) (hsj : A k s j) :
    G.Adj r (f q) := by
  have tf := triangleFree sat.1
  rcases noHex sat md ((tx p).mpr hip) (hf hpq) (hf hqs)
      ((ty s).mpr (A_symm hsj)).symm hy hx.symm with hs | h | h
  · exact (tf (hf hij).symm (hf hsj).symm (hf ((tx s).mp hs))).elim
  · exact ((tf (hf hij) (hf hip)) (hf ((ty p).mp h.symm))).elim
  · exact h.symm

theorem longTwin {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ}
    {f : Ix k → V} (hf : MapEdges (A k) G f) {d : Ix k}
    (hd : k+1 < d.val ∧ d.val < 2*k+1) {x y : V}
    (tx : Twin G f x 0) (ty : Twin G f y d) : G.Adj x y := by
  by_contra h
  obtain ⟨r, hx, hy⟩ := common sat md h
  let q₁ : Ix k := ⟨d.val-k, by omega⟩
  let p₁ : Ix k := ⟨d.val+1, by omega⟩
  let s₁ : Ix k := ⟨d.val+k+1, by omega⟩
  let q₂ : Ix k := ⟨2*k+2, by omega⟩
  let s₂ : Ix k := ⟨1, by omega⟩
  have he : A k 0 d := A_zero.mpr (by omega)
  have hr₁ : G.Adj r (f q₁) :=
    midOfPath sat md hf he tx ty h hx hy (p := p₁) (s := s₁)
      (by unfold A A_nat; simp only [Fin.val_zero]; dsimp [p₁]; omega)
      (by unfold A A_nat; dsimp [p₁,q₁]; omega)
      (by unfold A A_nat; dsimp [q₁,s₁]; omega)
      (by unfold A A_nat; dsimp [s₁]; omega)
  have hr₂ : G.Adj r (f q₂) :=
    midOfPath sat md hf he tx ty h hx hy (p := short k) (s := s₂)
      (A_zero.mpr (by dsimp [short]; omega))
      (by unfold A A_nat; dsimp [short,q₂]; omega)
      (by change A_nat k (2*k+2) 1; unfold A_nat; omega)
      (by change A_nat k 1 d.val; unfold A_nat; omega)
  exact triangleFree sat.1 hr₁ hr₂ (hf (show A k q₁ q₂ by unfold A A_nat; dsimp [q₁,q₂]; omega))

def expandIndex (k : ℕ) (i : Ix (k+1)) : Sum (Ix k) (Fin 3) :=
  if i.val = 1 then .inr 0
  else if i.val = k+2 then .inr 1
  else if i.val = 2*k+4 then .inr 2
  else if h : i.val < 1 then .inl ⟨i.val, by omega⟩
  else if h : i.val < k+2 then .inl ⟨i.val-1, by omega⟩
  else if h : i.val < 2*k+4 then .inl ⟨i.val-2, by omega⟩
  else .inl ⟨i.val-3, by have := i.isLt; omega⟩

def newOld (k : ℕ) (i : Fin 3) (u : Ix k) : Prop :=
  if i = 0 then A k 0 u else if i = 1 then A k (short k) u else 0 < u.val ∧ u.val < k+1

instance (k : ℕ) (i : Fin 3) (u : Ix k) : Decidable (newOld k i u) := by
  unfold newOld
  split <;> infer_instance

def expandRel (k : ℕ) (x y : Sum (Ix k) (Fin 3)) : Prop :=
  match x,y with
  | .inl u, .inl v => A k u v
  | .inr i, .inl u | .inl u, .inr i => newOld k i u
  | .inr i, .inr j => (i = 2 ∧ j ≠ 2) ∨ (j = 2 ∧ i ≠ 2)

instance : DecidableRel (expandRel k) := by
  intro x y
  cases x <;> cases y <;> first
  | exact inferInstanceAs (Decidable (A k _ _))
  | exact inferInstanceAs (Decidable (newOld k _ _))
  | exact inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem expand_ok :
    ∀ k : Fin 8, ∀ i j : Ix (k.val+1), A (k.val+1) i j →
      expandRel k.val (expandIndex k.val i) (expandIndex k.val j) := by
  decide +kernel

theorem shortTwin {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ} (hk : k ≤ 7)
    (maximal : ¬ ∃ f : Ix (k+1) → V, MapEdges (A (k+1)) G f)
    {f : Ix k → V} (hf : MapEdges (A k) G f) {x y : V}
    (tx : Twin G f x 0) (ty : Twin G f y (short k)) : G.Adj x y := by
  by_contra h
  obtain ⟨r, hx, hy⟩ := common sat md h
  have hr (q : Ix k) (h₁ : 0 < q.val) (h₂ : q.val < k+1) : G.Adj r (f q) := by
    let p : Ix k := ⟨q.val+k+1, by omega⟩
    let s : Ix k := ⟨q.val+2*k+1, by omega⟩
    exact midOfPath sat md hf (A_zero.mpr (by dsimp [short]; omega)) tx ty h hx hy
      (p := p) (s := s)
      (A_zero.mpr (by dsimp [p]; omega))
      (by unfold A A_nat; dsimp [p]; omega)
      (by unfold A A_nat; dsimp [s]; omega)
      (by unfold A A_nat; dsimp [short,s]; omega)
  let F : Sum (Ix k) (Fin 3) → V := Sum.elim f ![x,y,r]
  have hnew (i : Fin 3) (u : Ix k) (hu : newOld k i u) : G.Adj (![x,y,r] i) (f u) := by
    unfold newOld at hu
    fin_cases i
    · exact (tx u).mpr hu
    · exact (ty u).mpr hu
    · have hu' : 0 < u.val ∧ u.val < k+1 := hu
      exact hr u hu'.1 hu'.2
  refine maximal ⟨F ∘ expandIndex k, fun {i j} he => ?_⟩
  have hE := expand_ok ⟨k, by omega⟩ i j he
  change G.Adj (F (expandIndex k i)) (F (expandIndex k j))
  generalize expandIndex k i = a, expandIndex k j = b at hE ⊢
  rcases a with a | a <;> rcases b with b | b
  · exact hf hE
  · exact (hnew _ _ hE).symm
  · exact hnew _ _ hE
  · change (a = 2 ∧ b ≠ 2) ∨ (b = 2 ∧ a ≠ 2) at hE
    fin_cases a <;> fin_cases b <;> first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption

abbrev TwinEdges (G : Graph) (k : ℕ) :=
  ∀ (f : Ix k → V), MapEdges (A k) G f → ∀ (i j : Ix k) (x y : V),
    A k i j → Twin G f x i → Twin G f y j → G.Adj x y

theorem allTwinEdges {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ} (hk : k ≤ 7)
    (maximal : ¬ ∃ f : Ix (k+1) → V, MapEdges (A (k+1)) G f) : TwinEdges G k := by
  intro f hf i j x y he tx ty
  let d := j-i
  have hj : d+i = j := sub_add_cancel j i
  have h0 : Twin G (transSeed f i) x 0 := transTwin (by simpa only [zero_add] using tx)
  have hd : Twin G (transSeed f i) y d := transTwin (hj ▸ ty)
  have hdR : k+1 ≤ d.val ∧ d.val ≤ 2*k+1 := A_zero.mp ((delta i j).mp he)
  by_cases h₁ : d.val = k+1
  · have h' : d = short k := Fin.ext h₁
    exact shortTwin sat md hk maximal (transMap hf i) h0 (h' ▸ hd)
  by_cases h₂ : d.val = 2*k+1
  · have h' : d = far k := Fin.ext h₂
    have hji : short k+j = i := by
      rw [← hj, h', ← add_assoc, short_far, zero_add]
    have h0' : Twin G (transSeed f j) y 0 := transTwin (by simpa using ty)
    have hd' : Twin G (transSeed f j) x (short k) := transTwin (hji ▸ tx)
    exact (shortTwin sat md hk maximal (transMap hf j) h0' hd').symm
  exact longTwin sat md (transMap hf i) (by omega) h0 hd

end Erdos23Order23

/- Attachments and the largest Andrásfai subgraph. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators Classical
open scoped Fin.NatCast

theorem profile_cover {G : Graph} (tf : TriFree G) {k : ℕ} {f : Ix k → V}
    (hf : MapEdges (A k) G f) {x : V} {i : Ix k}
    (h : ∀ j, A k i j → G.Adj x (f j)) : Twin G f x i := by
  intro j
  refine ⟨?_, h j⟩
  intro he
  by_contra hn
  obtain ⟨r, hi, hj⟩ := baseCommon hn
  exact tf (h r hi).symm (hf hj).symm he

theorem attachCentered {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ}
    (hk : 1 ≤ k) {f : Ix k → V} (hf : MapEdges (A k) G f) {x : V}
    (h0 : G.Adj x (f 0)) (h2 : G.Adj x (f (twice k))) : Twin G f x (short k) := by
  have v2 : (twice k).val = 2*k+2 := Nat.mod_eq_of_lt (by omega)
  apply profile_cover (triangleFree sat.1) hf
  intro j hj
  by_cases hj0 : j.val = 0
  · have he : j = 0 := Fin.ext hj0
    exact he.symm ▸ h0
  by_cases hj2 : j.val = 2*k+2
  · have he : j = twice k := Fin.ext (hj2.trans v2.symm)
    exact he.symm ▸ h2
  have jpos : 2*k+2 < j.val := by
    unfold A A_nat at hj
    dsimp [short] at hj
    omega
  have jb := j.isLt
  let a : Ix k := ⟨j.val-(k+1), by omega⟩
  let b : Ix k := ⟨j.val-(2*k+1), by omega⟩
  have e₁ : A k 0 a := A_zero.mpr (by dsimp [a]; omega)
  have e₂ : A k a j := by change A_nat k (j.val-(k+1)) j.val; unfold A_nat; omega
  have e₃ : A k j b := by change A_nat k j.val (j.val-(2*k+1)); unfold A_nat; omega
  have e₄ : A k b (twice k) := by
    change A_nat k (j.val-(2*k+1)) (twice k).val
    rw [v2]
    unfold A_nat
    omega
  rcases noHex sat md h0 (hf e₁) (hf e₂) (hf e₃) (hf e₄) h2.symm with he | he | he
  · exact he
  · have he' := A_zero.mp ((reflects (triangleFree sat.1) hf).mp he)
    dsimp [b] at he'
    omega
  · have he' : A_nat k (j.val-(k+1)) (twice k).val := (reflects (triangleFree sat.1) hf).mp he
    rw [v2] at he'
    unfold A_nat at he'
    omega

theorem attachBoth {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ}
    (hk : 1 ≤ k) {f : Ix k → V} (hf : MapEdges (A k) G f) {x : V} (i : Ix k)
    (h0 : G.Adj x (f (i+far k))) (h2 : G.Adj x (f (i+short k))) : Twin G f x i := by
  let a := i+far k
  have h₁ : short k + a = i := by
    dsimp [a]
    rw [add_left_comm (short k) i, short_far, add_zero]
  have h₂ : twice k + a = i + short k := by
    rw [← short_twice k hk, add_assoc, h₁, add_comm]
  have h := untransTwin (attachCentered sat md hk (transMap hf a)
    (by simpa only [transSeed, zero_add] using h0)
    (by simpa only [transSeed, h₂] using h2))
  simpa only [h₁] using h

theorem replaceMap {G : Graph} {k : ℕ} {f : Ix k → V} {j : Ix k}
    (hf : MapEdges (A k) G f) {z : V} (hz : Twin G f z j) :
    MapEdges (A k) G (Function.update f j z) := by
  intro i l hel
  by_cases hi : i = j
  · subst i
    have hl : l ≠ j := fun hh => A_irrefl j (hh ▸ hel)
    simpa only [Function.update_self, Function.update_of_ne hl] using (hz l).mpr hel
  by_cases hl : l = j
  · subst l
    simpa only [Function.update_self, Function.update_of_ne hi] using ((hz i).mpr (A_symm hel)).symm
  simpa only [Function.update_of_ne hi, Function.update_of_ne hl] using hf hel

theorem replaceTwin {G : Graph} (tf : TriFree G) {k : ℕ}
    (te : TwinEdges G k) {f : Ix k → V} (hf : MapEdges (A k) G f) {j i : Ix k}
    {z x : V} (hz : Twin G f z j)
    (hx : Twin G (Function.update f j z) x i) : Twin G f x i := by
  let f' := Function.update f j z
  have hf' : MapEdges (A k) G f' := replaceMap hf hz
  have hz' : Twin G f' (f j) j := by
    intro l
    by_cases he : l = j
    · subst l
      change G.Adj (f j) (Function.update f j z j) ↔ A k j j
      rw [Function.update_self]
      exact ⟨fun h => (hz j).mp h.symm, fun h => (A_irrefl j h).elim⟩
    · simpa only [f', Function.update_of_ne he] using (reflects tf hf (i := j) (j := l))
  intro l
  by_cases he : l = j
  · subst l
    refine ⟨?_, fun h => te f' hf' i j x (f j) h hx hz'⟩
    intro h
    by_contra hn
    obtain ⟨r, hi, hj⟩ := baseCommon hn
    have hr : r ≠ j := fun he => A_irrefl j (he ▸ hj)
    have hrx : G.Adj x (f r) := by
      simpa only [Function.update_of_ne hr] using (hx r).mpr hi
    exact tf hrx.symm (hf hj).symm h
  · simpa only [Function.update_of_ne he] using hx l

theorem pred_succ (k : ℕ) : pred k + 1 = short k := by
  have h : (1 : Ix k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 3*k+2 by omega)]
  apply Fin.ext
  rw [Fin.val_add_eq_of_add_lt]
  · change k + (1 : Ix k).val = k+1
    rw [h]
  · change k + (1 : Ix k).val < 3*k+2
    rw [h]
    omega

theorem boundary {n : ℕ} [NeZero n] {P : Fin n → Prop}
    (yes : ∃ j, P j) (no : ∃ j, ¬ P j) : ∃ j, P (j+1) ∧ ¬ P j := by
  by_contra h
  obtain ⟨i, hi⟩ := no
  obtain ⟨j, hj⟩ := yes
  have all (m : ℕ) : ¬ P (i+(↑m : Fin n)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero] using hi
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact fun he => h ⟨_, he, ih⟩
  have hcast : ((↑(j-i).val) : Fin n) = j-i := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (j-i).isLt]
  exact all (j-i).val (by rwa [hcast, add_comm i, sub_add_cancel])

theorem attachBoundary {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ} (hk : 1 ≤ k)
    (te : TwinEdges G k) {f : Ix k → V} (hf : MapEdges (A k) G f) {x : V}
    (hx : G.Adj x (f (short k))) (hn : ¬ G.Adj x (f (pred k))) :
    Twin G f x 0 := by
  have tf := triangleFree sat.1
  obtain ⟨z, hzx, hzp⟩ := common sat md hn
  have e₁ : A k 0 (short k) := A_zero.mpr (by dsimp [short]; omega)
  have e₂ : A k 0 (far k) := A_zero.mpr (by dsimp [far]; omega)
  have e₃ : A k (far k) (pred k) := by
    change A_nat k (2*k+1) k
    unfold A_nat; omega
  have n₁ : ¬ A k (short k) (pred k) := by
    change ¬ A_nat k (k+1) k
    unfold A_nat; omega
  rcases noHex sat md hzx.symm hx (hf e₁).symm (hf e₂) (hf e₃) hzp with ha | hb | hc
  · have tz : Twin G f z (far k) :=
      attachBoth sat md hk hf (far k) (by simpa only [far_far] using hzp.symm)
        (by simpa only [add_comm (far k) (short k), short_far] using ha)
    have hne : short k ≠ far k := by
      intro h
      have := congrArg Fin.val h
      change k+1 = 2*k+1 at this
      omega
    let f' := Function.update f (far k) z
    have ht : Twin G f' x 0 :=
      attachBoth sat md hk (replaceMap hf tz) 0
        (by simpa only [zero_add, f', Function.update_self] using hzx)
        (by simpa only [zero_add, f', Function.update_of_ne hne] using hx)
    exact replaceTwin tf te hf tz ht
  · exact attachBoth sat md hk hf 0 (by simpa only [zero_add] using hb)
      (by simpa only [zero_add] using hx)
  · exact (n₁ ((reflects tf hf).mp hc)).elim

theorem attachNeighbor {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ} (hk : 1 ≤ k)
    (te : TwinEdges G k) {f : Ix k → V} (hf : MapEdges (A k) G f) {x : V}
    (hx : ∃ j, G.Adj x (f j)) : ∃ i, Twin G f x i := by
  have tf := triangleFree sat.1
  have hn : ∃ j, ¬ G.Adj x (f j) := by
    by_contra! h
    exact tf (h 0) (h (short k)) (hf (A_zero.mpr (by dsimp [short]; omega)))
  obtain ⟨j, hy, hn⟩ := boundary hx hn
  let a := j-(pred k)
  have h₀ : pred k + a = j := by rw [add_comm, sub_add_cancel]
  have h₁ : short k + a = j+1 := by rw [← pred_succ, add_right_comm, h₀]
  have h := untransTwin (attachBoundary sat md hk te (transMap hf a)
    (by simpa only [transSeed, h₁] using hy)
    (by simpa only [transSeed, h₀] using hn))
  exact ⟨_, h⟩

theorem attachAll {G : Graph} (sat : Sat G) (md : MinDeg G) {k : ℕ} (hk : 1 ≤ k)
    (te : TwinEdges G k) {f : Ix k → V} (hf : MapEdges (A k) G f)
    (x : V) : ∃ i, Twin G f x i := by
  by_cases hx : ∃ j, G.Adj x (f j)
  · exact attachNeighbor sat md hk te hf hx
  have hn : ¬ G.Adj x (f 0) := fun h => hx ⟨0,h⟩
  obtain ⟨z, hxz, hz0⟩ := common sat md hn
  obtain ⟨j, hj⟩ := attachNeighbor sat md hk te hf ⟨0,hz0.symm⟩
  obtain ⟨i, hi⟩ := attachNeighbor sat md hk te (replaceMap hf hj)
    ⟨j, by simpa only [Function.update_self] using hxz⟩
  exact ⟨i, replaceTwin (triangleFree sat.1) te hf hj hi⟩

noncomputable def Cost (G : Graph) (c : V → Bool) : ℕ :=
  ∑ i, ∑ j, if i<j ∧ G.Adj i j ∧ c i=c j then 1 else 0

theorem pentagon {G : Graph} (sat : Sat G) (md : MinDeg G)
    (badCut : ∀ c, 20 ≤ Cost G c) : ∃ f : Ix 1 → V, MapEdges (A 1) G f := by
  let c : V → Bool := fun x => decide (G.Adj 0 x)
  have hex : ∃ a b, G.Adj a b ∧ c a = c b := by
    by_contra! h
    have zeroCost : Cost G c = 0 := by
      unfold Cost
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun he => h i j he.2.1 he.2.2)
    have := badCut c
    omega
  obtain ⟨a,b,hab,hc⟩ := hex
  have tf := triangleFree sat.1
  have ha : ¬ G.Adj 0 a := by
    intro h
    have he : G.Adj 0 b := by simpa [c,h] using hc.symm
    exact tf h he hab
  have hb : ¬ G.Adj 0 b := by
    intro h
    have he : G.Adj 0 a := by simpa [c,h] using hc
    exact tf he h hab
  obtain ⟨x,hx,hax⟩ := common sat md ha
  obtain ⟨y,hy,hby⟩ := common sat md hb
  refine ⟨![0,b,x,y,a], ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | assumption | apply SimpleGraph.Adj.symm; assumption

/-- The finite order specialization of the hexagon-free classification in
Łuczak, Polcyn and Reiher, arXiv:2406.10745, Proposition 3.7. -/
theorem classify {G : Graph} (sat : Sat G) (md : MinDeg G) (badCut : ∀ c, 20 ≤ Cost G c) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧
      ∃ h : V → Ix k, Function.Surjective h ∧ ∀ i j, G.Adj i j → A k (h i) (h j) := by
  have tf := triangleFree sat.1
  let P (k : ℕ) := ∃ f : Ix k → V, MapEdges (A k) G f
  have h₁ : P 1 := pentagon sat md badCut
  let k := Nat.findGreatest P 7
  have hk₁ : 1 ≤ k := Nat.le_findGreatest (by decide) h₁
  have hk₂ : k ≤ 7 := Nat.findGreatest_le _
  have hP : P k := Nat.findGreatest_spec (by decide) h₁
  obtain ⟨f,hf⟩ := hP
  have hmax : ¬ P (k+1) := by
    intro h
    obtain ⟨g,hg⟩ := h
    have hc := Fintype.card_le_of_injective g (seed_inj tf hg)
    simp only [Fintype.card_fin] at hc
    have le : k+1 ≤ 7 := by omega
    have hm : k+1 ≤ k := Nat.le_findGreatest le (show P (k+1) from ⟨g,hg⟩)
    omega
  have te := allTwinEdges sat md hk₂ hmax
  choose h hh using attachAll sat md hk₁ te hf
  refine ⟨k,hk₁,hk₂,h,?_,?_⟩
  · intro i
    refine ⟨f i, ?_⟩
    by_contra hn
    obtain ⟨j, he, hne⟩ := distinguish hn
    exact hne ((reflects tf hf).mp ((hh (f i) j).mpr he))
  · intro i j hij
    by_contra hn
    obtain ⟨r, hir, hjr⟩ := baseCommon hn
    exact tf ((hh i r).mpr hir).symm ((hh j r).mpr hjr).symm hij

end Erdos23Order23

/- The admissible fibre size windows. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators Classical

noncomputable def fibre {k n : ℕ} (h : Fin n → Ix k) (i : Ix k) : ℕ :=
  (univ.filter fun v => h v = i).card

theorem weightedSum {k n : ℕ} (h : Fin n → Ix k) (F : Ix k → ℕ) :
    (∑ v, F (h v)) = ∑ i, fibre h i * F i := by
  rw [← Finset.sum_fiberwise univ h (fun v => F (h v))]
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ v ∈ univ.filter (fun v => h v = i), F (h v)) =
      ∑ v ∈ univ.filter (fun v => h v = i), F i := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  rw [he, Finset.sum_const]
  rfl

theorem fibre_total {k : ℕ} (h : V → Ix k) : (∑ i, fibre h i) = 23 := by
  simpa using (weightedSum h (fun _ => 1)).symm

theorem fibre_pos {k : ℕ} {h : V → Ix k} (hs : Function.Surjective h) (i : Ix k) :
    1 ≤ fibre h i := by
  obtain ⟨v,rfl⟩ := hs i
  exact Finset.card_pos.mpr ⟨v, by simp⟩

theorem fibre_degree {G : Graph} {k : ℕ} (md : MinDeg G) {h : V → Ix k}
    (hs : Function.Surjective h) (he : ∀ v w, G.Adj v w → A k (h v) (h w)) (i : Ix k) :
    8 ≤ ∑ j, if A k i j then fibre h j else 0 := by
  obtain ⟨v, hv⟩ := hs i
  have hle : (∑ u, if G.Adj v u then (1 : ℕ) else 0) ≤
      ∑ u, if A k i (h u) then (1 : ℕ) else 0 := by
    apply Finset.sum_le_sum
    intro u _
    by_cases ha : G.Adj v u
    · simp [ha, ← hv, he _ _ ha]
    · simp [ha]
  rw [degreeIndicator, weightedSum h (fun j => if A k i j then 1 else 0)] at hle
  simp only [mul_ite, Nat.mul_one, Nat.mul_zero] at hle
  exact (md v).trans hle

theorem rotSum {k : ℕ} (f : Ix k → ℕ) (a : Ix k) :
    (∑ i, f i) = ∑ i, f (i+a) :=
  Finset.sum_equiv (Equiv.addRight a).symm (by simp) (by simp)

theorem window_large {k : ℕ} (w : Ix k → ℕ)
    (md : ∀ i, 8 ≤ ∑ j, if A k i j then w j else 0) (a : Ix k) :
    8 ≤ ∑ j, if j.val < k+1 then w (j+a) else 0 := by
  have H := md (far k+a)
  rw [rotSum _ a] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have hb : A k (far k) j ↔ j.val < k+1 := by
    change A_nat k (2*k+1) j.val ↔ _
    unfold A_nat
    omega
  simp only [rot, hb]

theorem window_small {k : ℕ} (w : Ix k → ℕ) (total : ∑ i, w i = 23)
    (md : ∀ i, 8 ≤ ∑ j, if A k i j then w j else 0) (a : Ix k) :
    (∑ j, if j.val < k then w (j+a) else 0) ≤ 7 := by
  let last : Ix k := ⟨3*k+1, by omega⟩
  have h₁ := md (last+a)
  have h₂ := md (pred k+a)
  rw [rotSum _ a] at h₁ h₂ total
  simp only [rot] at h₁ h₂
  have hp (j : Ix k) :
      (if j.val < k then w (j+a) else 0) +
      (if A k last j then w (j+a) else 0) +
      (if A k (pred k) j then w (j+a) else 0) = w (j+a) := by
    have hj := j.isLt
    have h₁ : A k last j ↔ k ≤ j.val ∧ j.val < 2*k+1 := by
      change A_nat k (3*k+1) j.val ↔ _
      unfold A_nat; omega
    have h₂ : A k (pred k) j ↔ 2*k+1 ≤ j.val := by
      change A_nat k k j.val ↔ _
      unfold A_nat; omega
    simp only [h₁,h₂]
    split <;> split <;> split <;> omega
  have hh := Finset.sum_congr (s₁ := univ) rfl (fun j _ => hp j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,total] at hh
  omega

theorem segment {k : ℕ} (w : Ix k → ℕ) (a : Ix k) (n : ℕ) (hn : a.val+n ≤ 3*k+2) :
    (((List.ofFn w).drop a.val).take n).sum =
      ∑ j, if j.val < n then w (j+a) else 0 := by
  have hlist :
      ((List.ofFn w).drop a.val).take n =
        List.ofFn (fun j : Fin n => w (⟨j.val, by have := j.isLt; omega⟩+a)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (show n ≤ 3*k+2-a.val by omega)]
    · intro i hi hi'
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      have lt : i < n := by simpa using hi'
      rw [Fin.val_add_eq_of_add_lt (by change i+a.val < 3*k+2; omega)]
      change a.val+i = i+a.val
      omega
  rw [hlist,List.sum_ofFn, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · simp
  · intro i hi j hj he
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)
  · intro j _
    refine ⟨⟨j.val, by have := j.isLt; omega⟩, by simp [j.isLt], rfl⟩
  · intros
    rfl

end Erdos23Order23

/- Enumeration of integer fibre sizes for the non-pentagonal templates. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators

def Enumerate (p : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, r, xs => if r = 0 then [xs] else []
  | m+1, r, xs =>
    (List.range (r-m)).flatMap fun j =>
      let ys := (j+1)::xs
      if (ys.length < p-1 ∨ (ys.take (p-1)).sum ≤ 7) ∧
          (ys.length < p ∨ 8 ≤ (ys.take p).sum)
      then Enumerate p m (r-(j+1)) ys else []

def goodWindow (p : ℕ) (xs : List ℕ) : Prop := ∀ as bs, xs = as ++ bs →
  (bs.length < p-1 ∨ (bs.take (p-1)).sum ≤ 7) ∧
  (bs.length < p ∨ 8 ≤ (bs.take p).sum)

theorem sum_ge_length {xs : List ℕ} (h : ∀ x ∈ xs, 1 ≤ x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem enumerate_complete (p : ℕ) (ys xs : List ℕ)
    (h : ∀ x ∈ ys, 1 ≤ x) (win : goodWindow p (ys.reverse ++ xs)) :
    ys.reverse ++ xs ∈ Enumerate p ys.length ys.sum xs := by
  induction ys generalizing xs with
  | nil => simp [Enumerate]
  | cons x ys ih =>
    have hx := h x (by simp)
    have hy : ∀ y ∈ ys, 1 ≤ y := fun y hm => h y (by simp [hm])
    have hlen := sum_ge_length hy
    have H := win ys.reverse (x::xs) (by simp)
    have H' : goodWindow p (ys.reverse ++ x::xs) := by simpa using win
    rw [List.length_cons, List.sum_cons, Enumerate, List.mem_flatMap]
    refine ⟨x-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show x-1+1 = x by omega, if_pos H, Nat.add_sub_cancel_left]
    simpa using ih (x::xs) hy H'

def splitAt (k : ℕ) (i : Ix k) : Bool := decide (i.val < (3*k+2)/2)

def selected {k : ℕ} (i j : Ix k) : Prop :=
  i < j ∧ A k i j ∧ splitAt k i = splitAt k j

instance {k : ℕ} (i j : Ix k) : Decidable (selected i j) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _)))

def cutPairs (k : ℕ) : List (Ix k × Ix k) :=
  ((List.finRange (3*k+2)).product (List.finRange (3*k+2))).filter
    fun ij => decide (selected ij.1 ij.2)

def rotateLoss {k : ℕ} (ps : List (Ix k × Ix k)) (xs : List ℕ) (a : Ix k) : ℕ :=
  (ps.map fun ij => xs[(ij.1+a).val]?.getD 0 * xs[(ij.2+a).val]?.getD 0).sum

def winning (k : ℕ) (xs : List ℕ) : Bool :=
  (List.finRange (3*k+2)).any (fun a => decide (rotateLoss (cutPairs k) xs a ≤ 19))

def checked (k : ℕ) : Prop :=
  (Enumerate (k+1) (3*k+2) 23 []).all (winning k) = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem weight_check (k : ℕ) (hk₁ : 2 ≤ k) (hk₂ : k ≤ 7) : checked k := by
  interval_cases k <;> simp only [checked] <;> decide +kernel

end Erdos23Order23

/- Transfer a rotated weighted cut to the graph. -/

namespace Erdos23Order23

open Finset
open scoped BigOperators Classical

theorem weights_good {k : ℕ} (hk : 2 ≤ k) (w : Ix k → ℕ)
    (total : (∑ i, w i) = 23) (md : ∀ i, 8 ≤ ∑ j, if A k i j then w j else 0) :
    goodWindow (k+1) (List.ofFn w) := by
  intro as bs he
  have hlen : as.length+bs.length = 3*k+2 := by
    rw [← List.length_append, ← he, List.length_ofFn]
  have hdrop : (List.ofFn w).drop as.length = bs := by
    rw [he]
    simp
  constructor
  · by_cases hlt : bs.length < (k+1)-1
    · exact Or.inl hlt
    right
    have ha : as.length < 3*k+2 := by omega
    have hn : as.length+k ≤ 3*k+2 := by omega
    have h := window_small w total md ⟨as.length,ha⟩
    rw [← segment w ⟨as.length,ha⟩ k hn] at h
    simpa only [hdrop, Nat.add_sub_cancel] using h
  · by_cases hlt : bs.length < k+1
    · exact Or.inl hlt
    right
    have ha : as.length < 3*k+2 := by omega
    have hn : as.length+(k+1) ≤ 3*k+2 := by omega
    have h := window_large w md ⟨as.length,ha⟩
    rw [← segment w ⟨as.length,ha⟩ (k+1) hn] at h
    simpa only [hdrop] using h

theorem weight_has_cut {k : ℕ} (hk : 2 ≤ k) (hK : k ≤ 7) (w : Ix k → ℕ)
    (pos : ∀ i, 1 ≤ w i) (total : (∑ i, w i) = 23)
    (md : ∀ i, 8 ≤ ∑ j, if A k i j then w j else 0) :
    ∃ a, rotateLoss (cutPairs k) (List.ofFn w) a ≤ 19 := by
  let xs := List.ofFn w
  have hp : ∀ x ∈ xs.reverse, 1 ≤ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact pos i
  have hm := enumerate_complete (k+1) xs.reverse [] hp
    (by simpa only [List.reverse_reverse, List.append_nil] using weights_good hk w total md)
  have H : xs ∈ Enumerate (k+1) (3*k+2) 23 [] := by
    simpa only [xs, List.reverse_reverse, List.append_nil, List.length_reverse,
      List.length_ofFn, List.sum_reverse, List.sum_ofFn, total] using hm
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp (weight_check k hk hK) xs H)
  exact ⟨a, of_decide_eq_true ha⟩

theorem listFilterSum {α : Type*} (p : α → Prop) [DecidablePred p] (F : α → ℕ) (xs : List α) :
    ((xs.filter fun x => decide (p x)).map F).sum =
      (xs.map fun x => if p x then F x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [h, ih]

theorem listProdSum {α β : Type*} (F : α → β → ℕ) (xs : List α) (ys : List β) :
    ((xs.product ys).map fun p => F p.1 p.2).sum =
      (xs.map fun x => (ys.map (F x)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((ys.map (fun y => (x, y))) ++ xs.product ys).map
      (fun p => F p.1 p.2)).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_cons, List.sum_cons, ih]

theorem rotateLoss_eq {k : ℕ} (w : Ix k → ℕ) (a : Ix k) :
    rotateLoss (cutPairs k) (List.ofFn w) a =
      ∑ i, ∑ j, if selected i j then w (i+a)*w (j+a) else 0 := by
  have hg (i : Ix k) : (List.ofFn w)[i.val]?.getD 0 = w i := by
    have hi : i.val < (List.ofFn w).length := by
      rw [List.length_ofFn]
      exact i.isLt
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  unfold rotateLoss cutPairs
  simp only [hg, listFilterSum]
  rw [listProdSum (fun i j : Ix k => if selected i j then w (i+a)*w (j+a) else 0)]
  simp only [← List.ofFn_eq_map, List.sum_ofFn]

theorem double_lt {n : ℕ} (F : Fin n → Fin n → ℕ) (sym : ∀ i j, F i j = F j i)
    (diag : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = 2 * ∑ i, ∑ j, if i < j then F i j else 0 := by
  have H (i j : Fin n) :
      F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [diag]
    · simp [h, not_lt_of_ge h.le]
  have E := Finset.sum_congr (s₁ := univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := univ) rfl (fun j _ => H i j))
  simp only [Finset.sum_add_distrib] at E
  rw [E, Nat.two_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sym j i]

theorem cost_double {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (sym : ∀ ⦃i j⦄, R i j → R j i) (irr : ∀ i, ¬ R i i) (c : Fin n → Bool) :
    (∑ i, ∑ j, if R i j ∧ c i = c j then (1 : ℕ) else 0) =
      2 * ∑ i, ∑ j, if i < j ∧ R i j ∧ c i = c j then (1 : ℕ) else 0 := by
  let F (i j : Fin n) := if R i j ∧ c i = c j then (1 : ℕ) else 0
  have fs (i j : Fin n) : F i j = F j i := by
    have h : (R i j ∧ c i = c j) ↔ (R j i ∧ c j = c i) :=
      ⟨fun h => ⟨sym h.1, h.2.symm⟩, fun h => ⟨sym h.1, h.2.symm⟩⟩
    simp only [F, h]
  have fd (i : Fin n) : F i i = 0 := by simp [F, irr]
  refine (double_lt F fs fd).trans (congrArg (2 * ·) ?_)
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    by_cases h : i < j <;> simp [F, h]))

theorem groupTwice {k n : ℕ} (g : Fin n → Ix k) (F : Ix k → Ix k → ℕ) :
    (∑ u, ∑ v, F (g u) (g v)) = ∑ i, ∑ j, (fibre g i * fibre g j) * F i j := by
  calc
    _ = ∑ u, ∑ j, fibre g j * F (g u) j := by
      apply Finset.sum_congr rfl
      intro u _
      exact weightedSum g (F (g u))
    _ = ∑ i, fibre g i * (∑ j, fibre g j * F i j) :=
      weightedSum g (fun i => ∑ j, fibre g j * F i j)
    _ = _ := by simp only [Finset.mul_sum, Nat.mul_assoc]

theorem cut_rel {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (sym : ∀ ⦃i j⦄, R i j → R j i) (irr : ∀ i, ¬ R i i)
    {k : ℕ} {h : Fin n → Ix k} (he : ∀ i j, R i j → A k (h i) (h j)) (a : Ix k) :
    (∑ i, ∑ j, if i < j ∧ R i j ∧ splitAt k (h i-a) = splitAt k (h j-a) then (1 : ℕ) else 0) ≤
        rotateLoss (cutPairs k) (List.ofFn (fibre h)) a := by
  let g (v : Fin n) := h v-a
  let c (v : Fin n) := splitAt k (g v)
  let F (i j : Ix k) := if A k i j ∧ splitAt k i = splitAt k j then (1 : ℕ) else 0
  have he' : ∀ i j, R i j → A k (g i) (g j) := by
    intro i j hij
    exact (rot (g i) (g j) a).mp (by simpa only [g, sub_add_cancel] using he i j hij)
  have bound : (∑ i, ∑ j, if R i j ∧ c i = c j then (1 : ℕ) else 0) ≤
      ∑ i, ∑ j, F (g i) (g j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · rename_i h
      have hF : A k (g i) (g j) ∧ splitAt k (g i) = splitAt k (g j) := ⟨he' i j h.1, h.2⟩
      simp only [F, if_pos hF, le_refl]
    · exact Nat.zero_le _
  have hr (i : Ix k) : fibre g i = fibre h (i+a) := by simp only [fibre,g,sub_eq_iff_eq_add]
  rw [cost_double R sym irr c, groupTwice g F] at bound
  simp only [hr] at bound
  let W (i j : Ix k) := (fibre h (i+a)*fibre h (j+a))*F i j
  have Wsym : ∀ i j, W i j = W j i := by
    intro i j
    have hiff : (A k i j ∧ splitAt k i = splitAt k j) ↔ (A k j i ∧ splitAt k j = splitAt k i) :=
      ⟨fun h => ⟨A_symm h.1,h.2.symm⟩, fun h => ⟨A_symm h.1,h.2.symm⟩⟩
    simp only [W, F, hiff, Nat.mul_comm (fibre h (i+a)) (fibre h (j+a))]
  have Wdiag : ∀ i, W i i = 0 := by intro i; simp [W,F,A_irrefl]
  change 2 * (∑ i, ∑ j, if i < j ∧ R i j ∧ c i = c j then (1 : ℕ) else 0) ≤
    ∑ i, ∑ j, W i j at bound
  rw [double_lt W Wsym Wdiag] at bound
  have eq : (∑ i, ∑ j, if i < j then W i j else 0) =
      rotateLoss (cutPairs k) (List.ofFn (fibre h)) a := by
    rw [rotateLoss_eq]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij, W, F, selected, mul_ite]
  rw [eq] at bound
  change (∑ i, ∑ j, if i < j ∧ R i j ∧ c i = c j then (1 : ℕ) else 0) ≤ _
  omega

theorem cut_pullback {G : Graph} {k : ℕ} {h : V → Ix k}
    (he : ∀ i j, G.Adj i j → A k (h i) (h j)) (a : Ix k) :
    Cost G (fun v => splitAt k (h v-a)) ≤
      rotateLoss (cutPairs k) (List.ofFn (fibre h)) a :=
  cut_rel G.Adj (fun {i j} (h : G.Adj i j) => h.symm) (fun _ => G.irrefl) he a

theorem a1_cycle : ∀ i j : Ix 1, A 1 i j → 2*i+1=2*j ∨ 2*j+1=2*i := by
  decide +kernel

end Erdos23Order23

open Erdos23Order23 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1.H2 := by
  intro G sat md bad
  obtain ⟨k,h₁,h₇,h,hs,he⟩ := classify sat md bad
  by_cases hk : k = 1
  · subst k
    exact ⟨fun v => 2*h v, fun i j hij => a1_cycle _ _ (he i j hij)⟩
  · have h₂ : 2 ≤ k := by omega
    obtain ⟨a,ha⟩ := weight_has_cut h₂ h₇ (fibre h) (fibre_pos hs) (fibre_total h)
      (fibre_degree md hs he)
    have hu := cut_pullback he a
    have hl := bad (fun v => splitAt k (h v-a))
    change 20 ≤ Cost G _ at hl
    omega
