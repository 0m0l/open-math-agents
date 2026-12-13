import OMAStatements.S_mo_284442
import Mathlib

namespace T284
open FreeGroup

def lcp {β : Type} [DecidableEq β] : List β → List β → ℕ
  | a :: l, b :: m => if a = b then lcp l m + 1 else 0
  | _, _ => 0

theorem lcp_le_left {β : Type} [DecidableEq β] : ∀ (l m : List β), lcp l m ≤ l.length
  | [], _ => by simp [lcp]
  | a :: l, [] => by simp [lcp]
  | a :: l, b :: m => by
    simp only [lcp]; split_ifs
    · have := lcp_le_left l m; simp; omega
    · simp

theorem lcp_ultra {β : Type} [DecidableEq β] : ∀ (v w x : List β),
    min (lcp v w) (lcp v x) ≤ lcp w x
  | [], _, _ => by simp [lcp]
  | _ :: _, [], _ => by simp [lcp]
  | _ :: _, _ :: _, [] => by simp [lcp]
  | a :: v, b :: w, c :: x => by
    have := lcp_ultra v w x
    simp only [lcp]
    split_ifs <;> subst_vars <;> simp_all

theorem take_of_lcp {β : Type} [DecidableEq β] : ∀ (l m : List β),
    l.take (lcp l m) = m.take (lcp l m)
  | [], _ => by simp [lcp]
  | a :: l, [] => by simp [lcp]
  | a :: l, b :: m => by
    simp only [lcp]; split_ifs with h
    · subst h; simp [take_of_lcp l m]
    · simp

variable {α : Type} [DecidableEq α]

theorem isReduced_invRev {L : List (α × Bool)} (h : IsReduced L) : IsReduced (invRev L) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

theorem red_tail {x : α × Bool} {L : List (α × Bool)} (h : IsReduced (x :: L)) : IsReduced L := by
  cases L with
  | nil => exact IsReduced.nil
  | cons y L => exact (isReduced_cons_cons.1 h).2

theorem red_len : ∀ (Y Z : List (α × Bool)), IsReduced Y → IsReduced Z →
    (reduce (invRev Y ++ Z)).length + 2 * lcp Y Z = Y.length + Z.length
  | [], Z, _, hZ => by simp [lcp, invRev_empty, hZ.reduce_eq]
  | y :: Y, [], hY, _ => by
    simp [lcp, reduce_invRev, hY.reduce_eq, invRev_length]
  | y :: Y, z :: Z, hY, hZ => by
    by_cases hyz : y = z
    · subst hyz
      have hY' : IsReduced Y := red_tail hY
      have hZ' : IsReduced Z := red_tail hZ
      have ih := red_len Y Z hY' hZ'
      have hst : Red.Step (invRev Y ++ (y.1, !y.2) :: (y.1, !(!y.2)) :: Z) (invRev Y ++ Z) :=
        Red.Step.not
      have e1 : invRev (y :: Y) ++ y :: Z = invRev Y ++ (y.1, !y.2) :: (y.1, !(!y.2)) :: Z := by
        simp [invRev_cons, invRev]
      rw [e1, reduce.Step.eq hst]
      rw [show lcp (y :: Y) (y :: Z) = lcp Y Z + 1 by simp [lcp]]
      simp only [List.length_cons]
      omega
    · have hR : IsReduced (invRev (y :: Y) ++ z :: Z) := by
        have e1 : invRev (y :: Y) = invRev Y ++ [(y.1, !y.2)] := by simp [invRev_cons, invRev]
        rw [e1]
        refine IsReduced.append_overlap (L₂ := [(y.1, !y.2)]) ?_ ?_ (by simp)
        · rw [← e1]; exact isReduced_invRev hY
        · simp only [List.singleton_append, isReduced_cons_cons]
          refine ⟨fun h1 => ?_, hZ⟩
          by_contra h2
          apply hyz
          cases y; cases z; simp_all
        all_goals simp
      rw [hR.reduce_eq]
      simp [lcp, hyz, invRev_length]

theorem gp (y z : FreeGroup α) : (y⁻¹ * z).norm + 2 * lcp y.toWord z.toWord = y.norm + z.norm := by
  simp only [FreeGroup.norm, toWord_mul, toWord_inv]
  exact red_len _ _ isReduced_toWord isReduced_toWord

end T284
namespace T284
open FreeGroup

abbrev F := FreeGroup (Fin 2)
abbrev C := Multiplicative (ZMod 2)
abbrev G := F × C
def a : F := of 0
def b : F := of 1
def c : C := Multiplicative.ofAdd 1
def gA : G := (a, 1)
def gB0 : G := (b, 1)
def gB1 : G := (b, c)
def S : Finset G := {gA, gA⁻¹, gB0, gB0⁻¹, gB1, gB1⁻¹}
abbrev Γ := OMA.S_mo_284442.cayleyGraph S

theorem c_ne : c ≠ 1 := by decide
theorem c_mul : c * c = 1 := by decide
theorem c_inv : c⁻¹ = c := by decide
theorem C_cases (e : C) : e = 1 ∨ e = c := by
  induction e using Multiplicative.rec with
  | ofAdd x => fin_cases x <;> decide

theorem S_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem S_ne_one : ∀ s ∈ S, s ≠ 1 := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  have ha : a ≠ 1 := of_ne_one _
  have hb : b ≠ 1 := of_ne_one _
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gA, gB0, gB1, Prod.ext_iff, ha, hb]

def H : Subgroup F := Subgroup.zpowers a

noncomputable def flag (g : G) : ℕ := by
  classical exact if g.1 ∈ H ∧ g.2 ≠ 1 then 2 else 0

noncomputable def D (g : G) : ℕ := g.1.norm + flag g

theorem flag_le (g : G) : flag g ≤ 2 := by unfold flag; split_ifs <;> omega

theorem D_ge (g : G) : g.1.norm ≤ D g := by unfold D; omega

theorem toWord_H {h : F} (hh : h ∈ H) : ∀ x ∈ h.toWord, x.1 = 0 := by
  obtain ⟨n, rfl⟩ := hh
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, a, toWord_of_pow]
    intro x hx; rw [List.eq_of_mem_replicate hx]
  | negSucc k =>
    simp only [zpow_negSucc, a, toWord_inv, toWord_of_pow]
    intro x hx
    simp [invRev] at hx
    rw [hx]

theorem lcp_b_H {h : F} (hh : h ∈ H) (σ : Bool) : lcp [((1 : Fin 2), σ)] h.toWord = 0 := by
  have := toWord_H hh
  cases hw : h.toWord with
  | nil => simp [lcp]
  | cons x l =>
    have hx := this x (by rw [hw]; simp)
    simp only [lcp]
    rw [if_neg]
    intro he; rw [← he] at hx; simp at hx

theorem norm_bH (t : F) (ht : t = b ∨ t = b⁻¹) {h : F} (hh : h ∈ H) :
    (t⁻¹ * h).norm = h.norm + 1 := by
  have g := gp t h
  have hn : t.norm = 1 := by rcases ht with rfl | rfl <;> simp [b]
  have hl : lcp t.toWord h.toWord = 0 := by
    rcases ht with rfl | rfl
    · simpa [b] using lcp_b_H hh true
    · simpa [b, invRev] using lcp_b_H hh false
  omega

theorem D_mul_le (s : G) (hs : s ∈ S) (u : G) : D (s * u) ≤ D u + 1 := by
  obtain ⟨w, ε⟩ := u
  -- a-type generators
  have atype : ∀ t : F, t ∈ H → t.norm ≤ 1 → D ((t, (1:C)) * (w, ε)) ≤ D (w, ε) + 1 := by
    intro t ht htn
    have h1 : (t * w).norm ≤ t.norm + w.norm := norm_mul_le _ _
    have h2 : (t * w ∈ H) ↔ w ∈ H := Subgroup.mul_mem_cancel_left _ ht
    by_cases hw : w ∈ H <;> by_cases he : ε = 1 <;>
      simp [D, flag, Prod.mk_mul_mk, one_mul, h2, hw, he] <;> omega
  have btype : ∀ t : F, (t = b ∨ t = b⁻¹) → ∀ δ : C, D ((t, δ) * (w, ε)) ≤ D (w, ε) + 1 := by
    intro t ht δ
    have htn : t.norm = 1 := by rcases ht with rfl | rfl <;> simp [b]
    have h1 : (t * w).norm ≤ t.norm + w.norm := norm_mul_le _ _
    simp only [D, flag, Prod.mk_mul_mk]
    split_ifs with hA hB
    · have := norm_bH t ht hA.1
      rw [← mul_assoc, inv_mul_cancel, one_mul] at this
      omega
    · have := norm_bH t ht hA.1
      rw [← mul_assoc, inv_mul_cancel, one_mul] at this
      omega
    · omega
    · omega
  have haH : a ∈ H := Subgroup.mem_zpowers a
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact atype a haH (by simp [a])
  · exact atype a⁻¹ (H.inv_mem haH) (by simp [a])
  · exact btype b (Or.inl rfl) 1
  · exact btype b⁻¹ (Or.inr rfl) 1⁻¹
  · exact btype b (Or.inl rfl) c
  · exact btype b⁻¹ (Or.inr rfl) c⁻¹

theorem walk_lower : ∀ {g h : G} (p : Γ.Walk g h), D (g⁻¹ * h) ≤ p.length
  | _, _, .nil => by simp [D, flag]
  | g, h, .cons (v := g') hadj p => by
    have ih := walk_lower p
    have hs : g⁻¹ * g' ∈ S := by
      rcases hadj.2 with h1 | h1
      · exact h1
      · simpa using S_symm _ h1
    have := D_mul_le _ hs (g'⁻¹ * h)
    rw [show g⁻¹ * g' * (g'⁻¹ * h) = g⁻¹ * h by group] at this
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem walk_list : ∀ (l : List G) (g : G), (∀ s ∈ l, s ∈ S) →
    ∃ p : Γ.Walk g (g * l.prod), p.length = l.length
  | [], g, _ => ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by rw [SimpleGraph.Walk.length_copy]; rfl⟩
  | s :: l, g, hl => by
    obtain ⟨p, hp⟩ := walk_list l (g * s) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have hs : s ∈ S := hl s List.mem_cons_self
    have hadj : Γ.Adj g (g * s) := by
      refine ⟨fun h => S_ne_one s hs ?_, Or.inl (by simpa using hs)⟩
      simpa using h.symm
    refine ⟨SimpleGraph.Walk.cons hadj (p.copy rfl (by simp [mul_assoc])), ?_⟩
    simp [hp]

theorem dist_le_list (l : List G) (g : G) (hl : ∀ s ∈ l, s ∈ S) :
    Γ.dist g (g * l.prod) ≤ l.length := by
  obtain ⟨p, hp⟩ := walk_list l g hl
  exact hp ▸ SimpleGraph.dist_le p

def letter (x : Fin 2 × Bool) : G := (if x.2 then of x.1 else (of x.1)⁻¹, 1)

theorem letter_mem (x : Fin 2 × Bool) : letter x ∈ S := by
  obtain ⟨i, σ⟩ := x
  fin_cases i <;> cases σ <;> simp [letter, S, gA, gB0, gB1, a, b]

theorem prod_letters : ∀ L : List (Fin 2 × Bool), (L.map letter).prod = (mk L, 1)
  | [] => by simp; rfl
  | x :: L => by
    rw [List.map_cons, List.prod_cons, prod_letters L]
    obtain ⟨i, σ⟩ := x
    have : mk ((i, σ) :: L) = mk [(i, σ)] * mk L := by rw [mul_mk]; rfl
    rw [this]
    cases σ
    · simp [letter, inv_mk, invRev]; rfl
    · simp [letter]; rfl

def fixL (e : C) : List G := by
  classical exact if e = 1 then [] else [gB0⁻¹, gB1]

theorem fixL_prod (e : C) : (fixL e).prod = (1, e) := by
  unfold fixL
  rcases C_cases e with rfl | rfl
  · simp; rfl
  · rw [if_neg c_ne]; simp [gB0, gB1, b]

theorem fixL_len (e : C) : (fixL e).length ≤ 2 := by
  unfold fixL; split_ifs <;> simp

theorem fixL_mem (e : C) : ∀ s ∈ fixL e, s ∈ S := by
  unfold fixL; split_ifs <;> simp [S]

theorem gen_list (g : G) : ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length ≤ g.1.norm + 2 := by
  refine ⟨g.1.toWord.map letter ++ fixL g.2, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact letter_mem x
    · exact fixL_mem _ s h
  · rw [List.prod_append, prod_letters, fixL_prod, mk_toWord]; simp
  · have := fixL_len g.2; simp [FreeGroup.norm]; omega

theorem conn : Γ.Connected := by
  refine SimpleGraph.Connected.mk (fun g h => ?_)
  obtain ⟨l, hl, hp, -⟩ := gen_list (g⁻¹ * h)
  obtain ⟨p, -⟩ := walk_list l g hl
  rw [hp] at p
  exact ⟨p.copy rfl (by group)⟩

theorem dist_ge (g h : G) : D (g⁻¹ * h) ≤ Γ.dist g h := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist g h
  rw [← hp]; exact walk_lower p

theorem dist_le (g h : G) : Γ.dist g h ≤ (g⁻¹ * h).1.norm + 2 := by
  obtain ⟨l, hl, hp, hlen⟩ := gen_list (g⁻¹ * h)
  have := dist_le_list l g hl
  rw [hp, show g * (g⁻¹ * h) = h by group] at this
  omega

end T284
namespace T284
open FreeGroup OMA.S_mo_284442

theorem tree4 (P Q R T : F) : (P⁻¹*Q).norm + (R⁻¹*T).norm ≤
    max ((P⁻¹*R).norm + (Q⁻¹*T).norm) ((P⁻¹*T).norm + (Q⁻¹*R).norm) := by
  have e1 : R⁻¹*T = (P⁻¹*R)⁻¹*(P⁻¹*T) := by group
  have e2 : Q⁻¹*T = (P⁻¹*Q)⁻¹*(P⁻¹*T) := by group
  have e3 : Q⁻¹*R = (P⁻¹*Q)⁻¹*(P⁻¹*R) := by group
  rw [e1, e2, e3]
  have g1 := gp (P⁻¹*R) (P⁻¹*T)
  have g2 := gp (P⁻¹*Q) (P⁻¹*T)
  have g3 := gp (P⁻¹*Q) (P⁻¹*R)
  have u := lcp_ultra (P⁻¹*Q).toWord (P⁻¹*R).toWord (P⁻¹*T).toWord
  rw [le_max_iff]
  rcases le_total (lcp (P⁻¹*Q).toWord (P⁻¹*R).toWord) (lcp (P⁻¹*Q).toWord (P⁻¹*T).toWord) with h | h
  · rw [min_eq_left h] at u; right; omega
  · rw [min_eq_right h] at u; left; omega

theorem nd (x y : G) : (x⁻¹ * y).1.norm ≤ Γ.dist x y := (D_ge _).trans (dist_ge x y)

theorem hyp : FourPointHyperbolic Γ := by
  refine ⟨4, fun p q r s => ?_⟩
  have t := tree4 p.1 q.1 r.1 s.1
  have u1 := dist_le p q
  have u2 := dist_le r s
  have l1 := nd p r
  have l2 := nd q s
  have l3 := nd p s
  have l4 := nd q r
  simp only [Prod.fst_mul, Prod.fst_inv] at u1 u2 l1 l2 l3 l4
  rw [le_max_iff] at t
  rcases t with t | t
  · have := le_max_left (Γ.dist p r + Γ.dist q s) (Γ.dist p s + Γ.dist q r)
    omega
  · have := le_max_right (Γ.dist p r + Γ.dist q s) (Γ.dist p s + Γ.dist q r)
    omega

theorem closure_top : Subgroup.closure (S : Set G) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨l, hl, hp, -⟩ := gen_list g
  rw [← hp]
  exact (Subgroup.closure (S : Set G)).list_prod_mem (fun s hs => Subgroup.subset_closure (hl s hs))

theorem pos_reduced : ∀ L : List (Fin 2 × Bool), (∀ x ∈ L, x.2 = true) → IsReduced L
  | [], _ => IsReduced.nil
  | [_], _ => IsReduced.singleton
  | x :: y :: L, h => by
    rw [isReduced_cons_cons]
    refine ⟨fun _ => by rw [h x (by simp), h y (by simp)], pos_reduced (y :: L) ?_⟩
    intro t ht; exact h t (List.mem_cons_of_mem _ ht)

def Zw (n : ℕ) : List (Fin 2 × Bool) := (1, true) :: (List.replicate n (0, true) ++ [(1, true)])

theorem toWord_z (n : ℕ) : (b * a ^ n * b).toWord = Zw n := by
  rw [toWord_mul, toWord_mul, a, b, toWord_of_pow, toWord_of]
  rw [(pos_reduced ([(1, true)] ++ List.replicate n (0, true)) (by simp)).reduce_eq]
  rw [(pos_reduced _ (by simp)).reduce_eq]
  simp [Zw]

theorem toWord_anb (n : ℕ) : (a ^ n * b).toWord = List.replicate n (0, true) ++ [(1, true)] := by
  rw [toWord_mul, a, b, toWord_of_pow, toWord_of]
  rw [(pos_reduced _ (by simp)).reduce_eq]

theorem toWord_ban (n : ℕ) : (b * a ^ n).toWord = (1, true) :: List.replicate n (0, true) := by
  rw [toWord_mul, a, b, toWord_of_pow, toWord_of]
  rw [(pos_reduced _ (by simp)).reduce_eq]
  simp

def z (n : ℕ) : G := (b * a ^ n * b, 1)

theorem gA_pow (n : ℕ) : (List.replicate n gA).prod = (a ^ n, 1) := by
  rw [List.prod_replicate]; simp [gA]

theorem rep_mem (n : ℕ) : ∀ s ∈ List.replicate n gA, s ∈ S := by
  intro s hs; rw [List.eq_of_mem_replicate hs]; simp [S]

theorem dist_1B (x : G) (hx : x ∈ S) : Γ.dist 1 x = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 ⟨fun h => S_ne_one x hx h.symm, Or.inl (by simpa using hx)⟩

theorem dist_z (n : ℕ) : Γ.dist 1 (z n) = n + 2 := by
  apply le_antisymm
  · have := dist_le_list ([gB0] ++ List.replicate n gA ++ [gB0]) 1
      (by intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with (h | h) | h
          · rw [h]; simp [S]
          · exact rep_mem n s h
          · rw [h]; simp [S])
    rw [List.prod_append, List.prod_append, gA_pow] at this
    have e : (1 : G) * ([gB0].prod * (a ^ n, (1:C)) * [gB0].prod) = z n := by
      simp [z, gB0, Prod.ext_iff, mul_assoc]
    rw [e] at this; simpa using this
  · have := nd 1 (z n)
    simp only [inv_one, one_mul, z, FreeGroup.norm, toWord_z, Zw] at this
    simp at this
    change n + 2 ≤ Γ.dist 1 (b * a ^ n * b, 1)
    omega

theorem dist_Bz (n : ℕ) : Γ.dist gB0 (z n) = n + 1 ∧ Γ.dist gB1 (z n) = n + 1 := by
  have hlow : ∀ x : G, x.1 = b → n + 1 ≤ Γ.dist x (z n) := by
    intro x hx
    have := nd x (z n)
    simp only [Prod.fst_mul, Prod.fst_inv, hx, z] at this
    rw [show b⁻¹ * (b * a ^ n * b) = a ^ n * b by group] at this
    simp [FreeGroup.norm, toWord_anb] at this
    change n + 1 ≤ Γ.dist x (b * a ^ n * b, 1)
    omega
  refine ⟨le_antisymm ?_ (hlow gB0 rfl), le_antisymm ?_ (hlow gB1 rfl)⟩
  · have := dist_le_list (List.replicate n gA ++ [gB0]) gB0
      (by intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with h | h
          · exact rep_mem n s h
          · rw [h]; simp [S])
    rw [List.prod_append, gA_pow] at this
    have e : gB0 * ((a ^ n, (1:C)) * [gB0].prod) = z n := by
      simp [z, gB0, Prod.ext_iff, mul_assoc]
    rw [e] at this; simpa using this
  · have := dist_le_list (List.replicate n gA ++ [gB1]) gB1
      (by intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with h | h
          · exact rep_mem n s h
          · rw [h]; simp [S])
    rw [List.prod_append, gA_pow] at this
    have e : gB1 * ((a ^ n, (1:C)) * [gB1].prod) = z n := by
      simp [z, gB1, Prod.ext_iff, mul_assoc, c_mul]
    rw [e] at this; simpa using this

theorem z_in (n : ℕ) : z n ∈ cone Γ gB0 ∩ cone Γ gB1 := by
  obtain ⟨h0, h1⟩ := dist_Bz n
  refine ⟨?_, ?_⟩
  · show Γ.dist 1 gB0 + Γ.dist gB0 (z n) = Γ.dist 1 (z n)
    rw [dist_1B gB0 (by simp [S]), h0, dist_z]; ring
  · show Γ.dist 1 gB1 + Γ.dist gB1 (z n) = Γ.dist 1 (z n)
    rw [dist_1B gB1 (by simp [S]), h1, dist_z]; ring

end T284
namespace T284
open FreeGroup OMA.S_mo_284442

theorem lcp_rep (x y : Fin 2 × Bool) (hxy : x ≠ y) : ∀ n m : ℕ, n ≠ m →
    lcp (List.replicate n x ++ [y]) (List.replicate m x ++ [y]) = min n m
  | 0, 0, h => absurd rfl h
  | 0, m + 1, _ => by simp [lcp, List.replicate_succ, Ne.symm hxy]
  | n + 1, 0, _ => by simp [lcp, List.replicate_succ, hxy]
  | n + 1, m + 1, h => by
    have := lcp_rep x y hxy n m (fun e => h (by rw [e]))
    simp only [List.replicate_succ, List.cons_append, lcp, if_true, this]
    omega

theorem lcp_Zw (n m : ℕ) (h : n ≠ m) : lcp (Zw n) (Zw m) = min n m + 1 := by
  simp only [Zw, lcp, if_true]
  rw [lcp_rep _ _ (by decide) n m h]

theorem mem_cone_iff (x y : G) : y ∈ cone Γ x ↔ Γ.dist 1 x + Γ.dist x y = Γ.dist 1 y := Iff.rfl

theorem gen_B (e : C) : (b, e) ∈ S := by
  rcases C_cases e with rfl | rfl <;> simp [S, gB0, gB1]

theorem root_contra (r : G) (hr0 : r ∈ cone Γ gB0) (hr1 : r ∈ cone Γ gB1) (n m : ℕ) (hnm : n ≠ m)
    (hn : z n ∈ cone Γ r) (hm : z m ∈ cone Γ r) : False := by
  obtain ⟨w, ε⟩ := r
  rw [mem_cone_iff] at hr0 hr1 hn hm
  have key : ∀ k, Γ.dist 1 (w, ε) + Γ.dist (w, ε) (z k) = k + 2 →
      lcp w.toWord (Zw k) = w.norm := by
    intro k hk
    have h2 := nd 1 (w, ε)
    have h3 := nd (w, ε) (z k)
    simp only [inv_one, one_mul, Prod.fst_mul, Prod.fst_inv, z] at h2 h3
    have g := gp w (b * a ^ k * b)
    rw [toWord_z] at g
    have hz : (b * a ^ k * b).norm = k + 2 := by simp [FreeGroup.norm, toWord_z, Zw]
    have hl := lcp_le_left w.toWord (Zw k)
    have hwn : w.norm = w.toWord.length := rfl
    change Γ.dist 1 (w, ε) + Γ.dist (w, ε) (b * a ^ k * b, 1) = k + 2 at hk
    omega
  rw [dist_z] at hn hm
  have kn := key n hn
  have km := key m hm
  have u := lcp_ultra w.toWord (Zw n) (Zw m)
  rw [kn, km, min_self, lcp_Zw n m hnm] at u
  have hW : w.toWord = (Zw n).take w.norm := by
    have := take_of_lcp w.toWord (Zw n)
    rw [kn] at this
    rw [← this, FreeGroup.norm, List.take_length]
  have d1B0 := dist_1B gB0 (by simp [S])
  have d1B1 := dist_1B gB1 (by simp [S])
  rcases Nat.eq_zero_or_pos w.norm with h0 | hpos
  · -- w = 1
    have hw1 : w = 1 := by
      rw [h0, List.take_zero] at hW
      exact toWord_eq_nil_iff.1 hW
    subst hw1
    have h3 := nd ((1 : F), ε) (z n)
    simp only [Prod.fst_mul, Prod.fst_inv, inv_one, one_mul, z] at h3
    have hz : (b * a ^ n * b).norm = n + 2 := by simp [FreeGroup.norm, toWord_z, Zw]
    change Γ.dist 1 ((1 : F), ε) + Γ.dist ((1 : F), ε) (b * a ^ n * b, 1) = n + 2 at hn
    omega
  · obtain ⟨j, hj⟩ : ∃ j, w.norm = j + 1 := ⟨w.norm - 1, by omega⟩
    have hjn : j ≤ n := by have := min_le_left n m; omega
    have hwj : w = b * a ^ j := by
      apply toWord_injective
      rw [hW, hj, toWord_ban, Zw, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega), List.take_replicate, min_eq_left hjn]
    subst hwj
    -- upper bound on dist 1 r
    have hup : Γ.dist 1 (b * a ^ j, ε) ≤ j + 1 := by
      have := dist_le_list ([(b, ε)] ++ List.replicate j gA) 1
        (by intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with h | h
            · rw [h]; exact gen_B ε
            · exact rep_mem j s h)
      rw [List.prod_append, gA_pow] at this
      have e : (1 : G) * ([(b, ε)].prod * (a ^ j, (1:C))) = (b * a ^ j, ε) := by
        simp [Prod.ext_iff]
      rw [e] at this; simpa using this
    have hlow : ∀ x : G, x.1 = b → j + flag ((a ^ j, x.2⁻¹ * ε) : G) ≤ Γ.dist x (b * a ^ j, ε) := by
      intro x hx
      have := dist_ge x (b * a ^ j, ε)
      have e : x⁻¹ * (b * a ^ j, ε) = ((a ^ j, x.2⁻¹ * ε) : G) := by
        ext
        · simp [hx]
        · simp
      rw [e] at this
      simpa [D, a] using this
    have l0 := hlow gB0 rfl
    have l1 := hlow gB1 rfl
    have f0 : flag ((a ^ j, gB0.2⁻¹ * ε) : G) = 0 := by omega
    have f1 : flag ((a ^ j, gB1.2⁻¹ * ε) : G) = 0 := by omega
    have haj : a ^ j ∈ H := Subgroup.npow_mem_zpowers a j
    simp only [flag, haj, true_and] at f0 f1
    split_ifs at f0 f1 with q0 q1
    all_goals (have hc := c_ne; simp_all [gB0, gB1, c_inv])

end T284

open T284 in
theorem OMA.solution : type_of% @OMA.S_mo_284442.main := by
  intro h
  obtain ⟨roots, hr⟩ := h G S S_symm closure_top hyp gB0 gB1
  have hmem : ∀ n, ∃ ρ ∈ roots, z n ∈ OMA.S_mo_284442.cone Γ ρ := by
    intro n
    have := z_in n
    rw [hr] at this
    simpa using this
  choose f hf hfz using hmem
  obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨f n, hf n⟩ : roots))
  have hfe : f n = f m := congrArg Subtype.val he
  have hself : f n ∈ OMA.S_mo_284442.cone Γ (f n) := by
    show Γ.dist 1 (f n) + Γ.dist (f n) (f n) = Γ.dist 1 (f n)
    simp
  have hρ : f n ∈ OMA.S_mo_284442.cone Γ gB0 ∩ OMA.S_mo_284442.cone Γ gB1 := by
    rw [hr]
    exact Set.mem_iUnion₂.2 ⟨f n, hf n, hself⟩
  exact root_contra (f n) hρ.1 hρ.2 n m hnm (hfz n) (hfe ▸ hfz m)
