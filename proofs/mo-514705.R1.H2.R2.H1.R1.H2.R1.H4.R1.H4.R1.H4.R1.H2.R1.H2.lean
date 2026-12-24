import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Six-point triple-intersection completeness (mo-514705...H3.R1.H1):
Any three distinct three-element members A, B, C in a union-closed family F
with (A union B union C).card <= 6 that pairwise intersect force an abundant
coordinate, certified by integer Farkas branch-and-bound certificates on Fin 4,
Fin 5, and Fin 6.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2a

open Finset

inductive Cert where
  | leaf (D : ℕ) (J P : List (ℕ × ℕ × ℕ))
  | split (i : ℕ) (a b : Cert)
  deriving Inhabited

def posP : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, _) :: r, x => (bif x == i then m else 0) + posP r x

def posJ : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i then m else 0) + (bif x == j then m else 0) + posJ r x

def pos (J P : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ := posJ J x + posP P x

def neg : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i ||| j then m else 0) + neg r x

def rhs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _, _) :: r => m + rhs r

def mem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: r, x => a == x || mem r x

lemma mem_iff (l : List ℕ) (x : ℕ) : mem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons a r ih => simp only [mem, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, @eq_comm ℕ a x]

def wt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: r, x => (x % 2) * a + wt r (x / 2)

def loss (Z O : List ℕ) (p q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loss Z O p q n +
      (bif mem O n then q n else bif mem Z n then 0 else q n - p n)

def gain (O : List ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gain O p n + (bif mem O n then p n else 0)

def inJ (N : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, i, j) :: r => Nat.blt i N && Nat.blt j N && Nat.blt (i ||| j) N && inJ N r

def inG (G : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, _, g) :: r => mem G g && inG G r

def Cert.ok (N : ℕ) (G ws : List ℕ) (al be : ℕ) : Cert → List ℕ → List ℕ → Bool
  | .leaf D J P, Z, O =>
      inJ N J && inJ N P && inG G P &&
      Nat.blt (loss Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) N + rhs J)
        (D + gain O (fun x => D * (al * wt ws x) + pos J P x) N)
  | .split i a b, Z, O => a.ok N G ws al be (i :: Z) O && b.ok N G ws al be Z (i :: O)

lemma sum_ind (N i : ℕ) (hi : i < N) (m : ℕ) (v : ℕ → ℤ) :
    ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x = m * v i := by
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    have h : (b == i) = false := beq_eq_false_iff_ne.mpr hb
    simp [h]
  · intro h
    exact absurd (mem_range.mpr hi) h

lemma sum_push (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ P : List (ℕ × ℕ × ℕ), inJ N P = true → inG G P = true →
      ∑ x ∈ range N, ((posP P x : ℤ) - neg P x) * v x ≤ 0
  | [], _, _ => by simp [posP, neg]
  | (m, i, g) :: r, h, h' => by
      simp only [inJ, inG, Bool.and_eq_true, Nat.blt_eq, mem_iff] at h h'
      have ih := sum_push N G v push r h.2 h'.2
      have e : ∑ x ∈ range N, ((posP ((m, i, g) :: r) x : ℤ) - neg ((m, i, g) :: r) x) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| g then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((posP r x : ℤ) - neg r x) * v x := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (push g h'.1 i) (Int.natCast_nonneg m)
      linarith

lemma sum_rows (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) (P : List (ℕ × ℕ × ℕ))
    (hP : inJ N P = true) (hG : inG G P = true) :
    ∀ J : List (ℕ × ℕ × ℕ), inJ N J = true →
      ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x ≤ rhs J
  | [], _ => by simpa [pos, posJ, neg, rhs] using sum_push N G v push P hP hG
  | (m, i, j) :: r, h => by
      simp only [inJ, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := sum_rows N G v join push P hP hG r h.2
      have e : ∑ x ∈ range N,
            ((pos ((m, i, j) :: r) P x : ℤ) - (neg ((m, i, j) :: r) x + neg P x : ℕ)) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((bif x == j then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| j then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((pos r P x : ℤ) - (neg r x + neg P x : ℕ)) * v x := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N j h.1.1.2, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (join i j) (Int.natCast_nonneg m)
      simp only [rhs]
      push_cast at ih ⊢
      linarith

lemma sum_low (Z O : List ℕ) (p q : ℕ → ℕ) (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (hZ : ∀ i ∈ Z, v i = 0) (hO : ∀ i ∈ O, v i = 1) :
    ∀ n : ℕ, (gain O p n : ℤ) - loss Z O p q n ≤ ∑ x ∈ range n, ((p x : ℤ) - q x) * v x
  | 0 => by simp [gain, loss]
  | n + 1 => by
      have ih := sum_low Z O p q v bit hZ hO n
      rw [sum_range_succ]
      simp only [gain, loss, Nat.cast_add]
      cases h1 : mem O n
      · cases h2 : mem Z n
        · simp only [cond_false]
          rcases bit n with h | h <;> rw [h] <;> push_cast <;> omega
        · rw [hZ n ((mem_iff Z n).mp h2)]
          simp
          linarith
      · rw [hO n ((mem_iff O n).mp h1)]
        simp only [cond_true]
        linarith

lemma Cert.sound (N : ℕ) (G ws : List ℕ) (al be : ℕ) (v : ℕ → ℤ)
    (bit : ∀ i, v i = 0 ∨ v i = 1) (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ (c : Cert) (Z O : List ℕ), c.ok N G ws al be Z O = true →
      (∀ i ∈ Z, v i = 0) → (∀ i ∈ O, v i = 1) →
      0 ≤ ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x
  | .leaf D J P, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have a := sum_low Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) v bit hZ hO N
      have b := sum_rows N G v join push P h2 h3 J h1
      have e : ∑ x ∈ range N, (((D * (al * wt ws x) + pos J P x : ℕ) : ℤ) -
            ((D * be + (neg J x + neg P x) : ℕ) : ℤ)) * v x =
          D * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x +
          ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        push_cast
        ring
      rw [e] at a
      have h4' := (Nat.cast_lt (α := ℤ)).mpr h4
      push_cast at h4'
      by_contra! hneg
      have : (D : ℤ) * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x ≤ D * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg D)
      push_cast at a b
      linarith
  | .split i c d, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true] at h
      rcases bit i with hi | hi
      · exact Cert.sound N G ws al be v bit join push c _ _ h.1
          (by simpa using ⟨hi, hZ⟩) hO
      · exact Cert.sound N G ws al be v bit join push d _ _ h.2 hZ
          (by simpa using ⟨hi, hO⟩)

def dec (K x : ℕ) : Finset (Fin K) := univ.filter (fun a => x.testBit a.val)

lemma mem_dec {K x : ℕ} (a : Fin K) : a ∈ dec K x ↔ x.testBit a.val = true := by simp [dec]

lemma dec_or (K i j : ℕ) : dec K (i ||| j) = dec K i ∪ dec K j := by
  ext a
  simp [mem_dec]

lemma dec_and (K i j : ℕ) : dec K (i &&& j) = dec K i ∩ dec K j := by
  ext a
  simp [mem_dec]

lemma dec_top (K : ℕ) : dec K (2 ^ K - 1) = univ := by
  ext a
  simp [mem_dec, a.isLt]

lemma dec_inj {K x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K) (h : dec K x = dec K y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    simp only [mem_dec] at this
    exact Bool.eq_iff_iff.mpr this
  · have hK : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hK), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hK)]

lemma dec_image (K : ℕ) : (range (2 ^ K)).image (dec K) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn, card_range]
  · simp
  · intro x hx y hy h
    exact dec_inj (by simpa using hx) (by simpa using hy) h

lemma sum_dec (K : ℕ) (D : Finset (Finset (Fin K))) (s : Finset (Fin K) → ℤ) :
    ∑ U ∈ D, s U = ∑ x ∈ range (2 ^ K), s (dec K x) * (if dec K x ∈ D then (1 : ℤ) else 0) := by
  have h : ∑ U ∈ D, s U = ∑ U : Finset (Fin K), s U * (if U ∈ D then (1 : ℤ) else 0) := by
    simp [mul_ite]
  rw [h, ← dec_image K, sum_image]
  intro x hx y hy h
  exact dec_inj (by simpa using hx) (by simpa using hy) h

def pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

lemma mem_pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

lemma map_pull_eq {m c : ℕ} (e : Fin c ↪ Fin m) {X : Finset (Fin m)}
    (hX : X ⊆ univ.map e) : (pull e X).map e = X := by
  ext a
  simp only [mem_map, mem_pull]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hX ha)
    exact ⟨i, ha, rfl⟩

lemma score_sum {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) :
    ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) =
      ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  have h : ∀ X ∈ F, (if e i ∈ X then (1 : ℤ) else -1) =
      2 * (if e i ∈ X then (1 : ℤ) else 0) - 1 := by
    intro X _
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

lemma local_criterion {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = univ.map e := ⟨_, rfl⟩
  have pos : 0 ≤ ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) := by
    have maps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_nonneg
    intro K _
    have inj : ∀ X ∈ F.filter (fun X => X \ B = K), ∀ Y ∈ F.filter (fun X => X \ B = K),
        pull e X = pull e Y → X = Y := by
      intro X hX Y hY h
      have hx := (mem_filter.mp hX).2
      have hy := (mem_filter.mp hY).2
      ext a
      by_cases ha : a ∈ B
      · rw [hB] at ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        rw [← mem_pull, ← mem_pull, h]
      · have h1 : a ∈ X \ B ↔ a ∈ Y \ B := by rw [hx, hy]
        simpa [ha] using h1
    have key := loc ((F.filter (fun X => X \ B = K)).image (pull e)) (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      obtain ⟨hYF, hYK⟩ := mem_filter.mp hY
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc X hXF Y hYF, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hYK, union_self]
      · ext i
        simp [mem_pull]) (by
      intro H hH U hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      have hz : H.map e \ B = ∅ := by
        rw [hB]
        exact sdiff_eq_empty_iff_subset.mpr (map_subset_map.mpr (subset_univ _))
      refine mem_image.mpr ⟨X ∪ H.map e, mem_filter.mpr ⟨huc X hXF _ hH, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hz, union_empty]
      · ext i
        simp [mem_pull])
    rw [sum_image inj] at key
    simpa only [mem_pull] using key
  by_contra! h
  rw [score_sum] at pos
  have up : ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) ≤ ∑ i, w i * (-1) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have := h (e i)
    omega
  rw [← sum_mul] at up
  linarith

def listOr : List ℕ → ℕ
  | [] => 0
  | g :: r => g ||| listOr r

lemma union_listOr {m K : ℕ} (F : Finset (Finset (Fin m))) (e : Fin K ↪ Fin m)
    (D : Finset (Finset (Fin K)))
    (gens : ∀ H : Finset (Fin K), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) :
    ∀ G : List ℕ, (∀ g ∈ G, (dec K g).map e ∈ F) →
      ∀ U ∈ D, U ∪ dec K (listOr G) ∈ D
  | [], _, U, hU => by simpa [listOr, dec] using hU
  | g :: r, hG, U, hU => by
      have ih := union_listOr F e D gens r (fun x hx => hG x (by simp [hx])) U hU
      have hmem := gens (dec K g) (hG g (by simp)) _ ih
      simpa only [listOr, dec_or, union_assoc, union_comm (dec K g)] using hmem

def wf (ws : List ℕ) (i : ℕ) : ℕ := ws.getD i 0

structure Conf where
  G : List ℕ
  ws : List ℕ
  al : ℕ
  be : ℕ
  c : Cert
  deriving Inhabited

def Conf.ok (K : ℕ) (t : Conf) : Bool :=
  (listOr t.G == 2 ^ K - 1) &&
  t.c.ok (2 ^ K) t.G t.ws t.al t.be [] [2 ^ K - 1] &&
  (decide (0 < t.al) && decide (2 * t.be = t.al * ∑ i : Fin K, wf t.ws i) &&
    decide (0 < ∑ i : Fin K, wf t.ws i) &&
    (List.range (2 ^ K)).all fun x =>
      Nat.beq (wt t.ws x) (∑ i : Fin K, bif x.testBit i.val then wf t.ws i else 0))

lemma Conf.sound {m K : ℕ} (t : Conf) (ht : t.ok K = true) (F : Finset (Finset (Fin m)))
    (e : Fin K ↪ Fin m) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hG : ∀ g ∈ t.G, (dec K g).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  simp only [Conf.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨⟨hor, hc⟩, ⟨⟨hal, hbe⟩, hwp⟩, hw⟩ := ht
  apply local_criterion F e (fun i => (wf t.ws i : ℤ)) (fun i => Int.natCast_nonneg _)
    (by exact_mod_cast hwp) huc
  intro D closed gens
  by_cases hDne : D.Nonempty
  · obtain ⟨U₀, hU₀⟩ := hDne
    have huniv : univ ∈ D := by
      have h1 := union_listOr F e D gens t.G hG U₀ hU₀
      rwa [hor, dec_top, Finset.union_eq_right.mpr (subset_univ U₀)] at h1
    let v (i : ℕ) : ℤ := if dec K i ∈ D then 1 else 0
    have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
    have join (i j) : v i + v j - v (i ||| j) ≤ 1 := by
      dsimp only [v]
      rw [dec_or]
      by_cases a : dec K i ∈ D <;> by_cases b : dec K j ∈ D
      · simp [a, b, closed _ a _ b]
      all_goals simp only [a, b, if_true, if_false]; split_ifs <;> omega
    have push : ∀ g ∈ t.G, ∀ i, v i ≤ v (i ||| g) := by
      intro g hg i
      dsimp only [v]
      rw [dec_or]
      by_cases a : dec K i ∈ D
      · simp [a, gens _ (hG g hg) _ a]
      · simp only [a, if_false]; split_ifs <;> omega
    have htop : ∀ i ∈ ([2 ^ K - 1] : List ℕ), v i = 1 := by
      intro i hi
      simp only [List.mem_singleton] at hi
      subst hi
      simp [v, dec_top, huniv]
    have key := Cert.sound (2 ^ K) t.G t.ws t.al t.be v bit join push t.c [] [2 ^ K - 1] hc
      (by simp) htop
    rw [sum_dec]
    have e1 : ∀ x ∈ range (2 ^ K), (t.al : ℤ) * ((∑ i : Fin K, (wf t.ws i : ℤ) *
          (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
        2 * (((t.al : ℤ) * wt t.ws x - t.be) * v x) := by
      intro x hx
      have h1 := Nat.eq_of_beq_eq_true (hw x (mem_range.mp hx))
      have h2 : ∑ i : Fin K, (wf t.ws i : ℤ) * (if i ∈ dec K x then (1 : ℤ) else -1) =
          2 * wt t.ws x - ∑ i : Fin K, (wf t.ws i : ℤ) := by
        rw [h1]
        push_cast
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hb : x.testBit i.val = true
        · have h' : i ∈ dec K x := (mem_dec i).mpr hb
          simp only [h', hb, if_true, cond_true]
          ring
        · have h' : i ∉ dec K x := fun h => hb ((mem_dec i).mp h)
          simp only [Bool.not_eq_true] at hb
          simp only [h', hb, if_false, cond_false]
          push_cast
          ring
      have h3 : (2 : ℤ) * t.be = t.al * ∑ i : Fin K, (wf t.ws i : ℤ) := by exact_mod_cast hbe
      rw [h2]
      change _ * (_ * v x) = _
      linear_combination (v x) * h3
    have e2 : (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
          (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
        2 * ∑ x ∈ range (2 ^ K), ((t.al : ℤ) * wt t.ws x - t.be) * v x := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl e1
    have h5 : 0 ≤ (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
          (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) := by
      rw [e2]; linarith
    exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast hal)
  · rw [not_nonempty_iff_eq_empty.mp hDne]
    simp

lemma coordinates {V : Type} [DecidableEq V] (B : Finset V) {b : ℕ} (size : B.card = b) :
    ∃ e : Fin b ↪ V, univ.map e = B := by
  classical
  let h : Fin b ≃ B := Fintype.equivOfCardEq (by simpa using size.symm)
  let e := h.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨e, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (h i).2
  · intro hv
    exact mem_map.mpr ⟨h.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (h.apply_symm_apply _)⟩

def permDigit (K p idx : ℕ) : ℕ := (p / K ^ idx) % K

def permInj (K p : ℕ) : Bool :=
  (List.range K).all fun i => Nat.blt (permDigit K p i) K &&
    ((List.range K).all fun j => !(i != j) || !(permDigit K p i == permDigit K p j))

def permEmb (K p : ℕ) (hp : permInj K p = true) : Fin K ↪ Fin K where
  toFun i := ⟨permDigit K p i.val, by
    simp only [permInj, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at hp
    exact (hp i.val i.isLt).1⟩
  inj' i j hij := by
    by_contra hne
    have hval : permDigit K p i.val = permDigit K p j.val := congrArg Fin.val hij
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [permInj, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hp
    have h2 := (hp i.val i.isLt).2 j.val j.isLt
    rcases h2 with h | h
    · exact hne_val h
    · exact h hval

lemma permEmb_val (K p : ℕ) (hp : permInj K p = true) (i : Fin K) :
    (permEmb K p hp i).val = permDigit K p i.val := rfl

def hasPerm (K p : ℕ) (G L : List ℕ) : Bool :=
  permInj K p &&
  G.all fun g => L.any fun l => (List.range K).all fun i => g.testBit i == l.testBit (permDigit K p i)

lemma perm_carries_eq {K p g l : ℕ} (hp : permInj K p = true)
    (hgl : ((List.range K).all fun i => g.testBit i == l.testBit (permDigit K p i)) = true) :
    (dec K g).map (permEmb K p hp) = dec K l := by
  have hbij : Function.Bijective (permEmb K p hp) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨(permEmb K p hp).injective, rfl⟩
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hgl
  ext b
  obtain ⟨i, rfl⟩ := hbij.2 b
  simp only [mem_map, mem_dec]
  constructor
  · rintro ⟨a, ha, hea⟩
    have hai : a = i := (permEmb K p hp).injective hea
    subst hai
    rw [permEmb_val, ← hgl a.val a.isLt]
    exact ha
  · intro hb
    refine ⟨i, ?_, rfl⟩
    rw [permEmb_val] at hb
    rw [hgl i.val i.isLt]
    exact hb

lemma hasPerm_sound {m K p : ℕ} (F : Finset (Finset (Fin m))) (e : Fin K ↪ Fin m)
    (G L : List ℕ) (hL : ∀ l ∈ L, (dec K l).map e ∈ F) (hh : hasPerm K p G L = true) :
    ∃ e' : Fin K ↪ Fin m, ∀ g ∈ G, (dec K g).map e' ∈ F := by
  simp only [hasPerm, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hh
  obtain ⟨hp, hall⟩ := hh
  refine ⟨(permEmb K p hp).trans e, fun g hg => ?_⟩
  obtain ⟨l, hlL, hgl⟩ := hall g hg
  rw [← Finset.map_map, perm_carries_eq hp (List.all_eq_true.mpr hgl)]
  exact hL l hlL

def masks3 (K : ℕ) : List ℕ :=
  (List.range (2 ^ K)).filter fun x => Nat.beq (dec K x).card 3

def checkAll3 (K : ℕ) (CS : List Conf) (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let ms := masks3 K
  ms.all fun y0 => ms.all fun y1 => ms.all fun y2 =>
    !(Nat.blt y0 y1 && Nat.blt y1 y2 &&
      ((y0 ||| y1 ||| y2) == (2 ^ K - 1)) &&
      !((y0 &&& y1) == 0) && !((y0 &&& y2) == 0) && !((y1 &&& y2) == 0)) ||
    tbl.any fun r =>
      (r.1 == y0) && (r.2.1 == y1) && (r.2.2.1 == y2) &&
      match CS[r.2.2.2.1]? with
      | some c => hasPerm K r.2.2.2.2 c.G [y0, y1, y2]
      | none => false

lemma checkAll3_sound {m K : ℕ} (CS : List Conf) (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCS : ∀ c ∈ CS, c.ok K = true) (hchk : checkAll3 K CS tbl = true)
    (F : Finset (Finset (Fin m))) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (e : Fin K ↪ Fin m) (y0 y1 y2 : ℕ)
    (hy0 : y0 < 2 ^ K) (hy1 : y1 < 2 ^ K) (hy2 : y2 < 2 ^ K)
    (hc0 : (dec K y0).card = 3) (hc1 : (dec K y1).card = 3) (hc2 : (dec K y2).card = 3)
    (hord0 : y0 < y1) (hord1 : y1 < y2)
    (hcov : y0 ||| y1 ||| y2 = 2 ^ K - 1)
    (hi01 : y0 &&& y1 ≠ 0) (hi02 : y0 &&& y2 ≠ 0) (hi12 : y1 &&& y2 ≠ 0)
    (hf0 : (dec K y0).map e ∈ F) (hf1 : (dec K y1).map e ∈ F) (hf2 : (dec K y2).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  have hm0 : y0 ∈ masks3 K := List.mem_filter.mpr ⟨List.mem_range.mpr hy0, by simpa using hc0⟩
  have hm1 : y1 ∈ masks3 K := List.mem_filter.mpr ⟨List.mem_range.mpr hy1, by simpa using hc1⟩
  have hm2 : y2 ∈ masks3 K := List.mem_filter.mpr ⟨List.mem_range.mpr hy2, by simpa using hc2⟩
  dsimp [checkAll3] at hchk
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk y0 hm0) y1 hm1) y2 hm2
  have hcond : (Nat.blt y0 y1 && Nat.blt y1 y2 &&
      ((y0 ||| y1 ||| y2) == (2 ^ K - 1)) &&
      !((y0 &&& y1) == 0) && !((y0 &&& y2) == 0) && !((y1 &&& y2) == 0)) = true := by
    simp [Nat.blt_eq, beq_eq_false_iff_ne, hord0, hord1, hcov, hi01, hi02, hi12]
  simp only [hcond, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hrow
  obtain ⟨r, _, ⟨⟨⟨_, _⟩, _⟩, hrp⟩⟩ := hrow
  cases hget : CS[r.2.2.2.1]? with
  | none => simp [hget] at hrp
  | some c =>
      rw [hget] at hrp
      have hL : ∀ l ∈ ([y0, y1, y2] : List ℕ), (dec K l).map e ∈ F := by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
      obtain ⟨e', he'⟩ := hasPerm_sound F e c.G [y0, y1, y2] hL hrp
      exact Conf.sound c (hCS c (List.mem_of_getElem? hget)) F e' huc he'

def CS4 : List Conf := [
  { G := [7, 11, 13], ws := [1, 1, 1, 1], al := 2, be := 4, c := .leaf 1 [(2, 2, 4), (2, 6, 8)] [(2, 0, 7), (2, 0, 11), (2, 1, 13)] }
]

private theorem conf4_0_ok : (CS4[0]!).ok 4 = true := by decide +kernel
private theorem CS4_ok : ∀ c ∈ CS4, c.ok 4 = true := by
  intro c hc; simp only [CS4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl; exact conf4_0_ok

def tbl4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 11, 13, 0, 228), (7, 11, 14, 0, 225), (7, 13, 14, 0, 210), (11, 13, 14, 0, 147)
]

private theorem chk4_ok : checkAll3 4 CS4 tbl4 = true := by decide +kernel

def CS5 : List Conf := [
  { G := [7, 11, 19], ws := [3, 3, 2, 2, 2], al := 2, be := 12, c := .split 0 (.leaf 1 [(2, 5, 16), (2, 6, 8), (2, 9, 16), (2, 10, 16), (2, 12, 17), (2, 12, 18)] [(4, 1, 11), (2, 1, 19), (6, 2, 19), (4, 4, 7), (2, 4, 11), (2, 4, 19), (6, 8, 7), (2, 16, 7), (4, 19, 11), (4, 20, 7), (4, 24, 11)]) (.leaf 1 [(4, 1, 4), (2, 1, 20), (4, 2, 4), (2, 2, 12), (2, 5, 8), (4, 5, 16), (2, 6, 16), (4, 6, 24), (2, 8, 17), (4, 8, 21), (2, 9, 20), (2, 10, 16), (2, 12, 18)] [(20, 0, 7), (4, 0, 11), (12, 0, 19), (8, 7, 11), (8, 7, 19), (8, 19, 11)]) },
  { G := [7, 11, 21], ws := [4, 3, 3, 2, 2], al := 2, be := 14, c := .split 0 (.leaf 1 [(2, 4, 9), (2, 4, 18), (2, 6, 8), (4, 10, 20)] [(6, 1, 7), (4, 2, 11), (4, 2, 21), (4, 4, 11), (6, 8, 7), (2, 8, 21), (4, 12, 21), (2, 16, 7), (4, 16, 11), (4, 16, 21), (2, 17, 7), (2, 18, 7), (4, 24, 11), (2, 24, 21)]) (.leaf 1 [(2, 1, 2), (2, 1, 8), (2, 1, 24), (2, 2, 12), (2, 2, 17), (2, 3, 16), (4, 4, 9), (2, 6, 18), (4, 10, 20), (2, 12, 18)] [(26, 0, 7), (4, 0, 11), (4, 0, 21), (10, 7, 11), (10, 7, 21), (4, 8, 21), (8, 16, 11), (4, 24, 21)]) },
  { G := [7, 11, 28], ws := [2, 2, 3, 3, 2], al := 2, be := 12, c := .split 0 (.leaf 1 [(2, 4, 10), (2, 6, 8), (2, 8, 18), (2, 9, 16)] [(8, 1, 28), (2, 2, 11), (6, 2, 28), (4, 3, 7), (4, 4, 11), (2, 5, 11), (2, 7, 11), (2, 8, 28), (2, 16, 7), (4, 16, 11), (4, 17, 7), (2, 18, 28), (2, 20, 28), (2, 24, 11)]) (.split 1 (.leaf 1 [(2, 3, 20), (2, 4, 9), (2, 4, 10), (2, 4, 18), (2, 6, 8), (2, 8, 17), (2, 8, 18)] [(10, 0, 7), (2, 0, 11), (4, 0, 28), (8, 2, 28), (2, 5, 28), (8, 7, 11), (4, 16, 7), (4, 16, 11), (2, 17, 28), (2, 24, 11)]) (.leaf 1 [(2, 1, 20), (2, 1, 24), (2, 4, 9), (2, 4, 10), (2, 4, 18), (2, 5, 8), (2, 6, 8), (2, 8, 18)] [(10, 0, 7), (2, 0, 11), (4, 0, 28), (8, 1, 28), (8, 2, 28), (8, 7, 11), (2, 16, 7), (6, 16, 11), (4, 17, 7)])) }
]

private theorem conf5_0_ok : (CS5[0]!).ok 5 = true := by decide +kernel
private theorem conf5_1_ok : (CS5[1]!).ok 5 = true := by decide +kernel
private theorem conf5_2_ok : (CS5[2]!).ok 5 = true := by decide +kernel
private theorem CS5_ok : ∀ c ∈ CS5, c.ok 5 = true := by
  intro c hc; simp only [CS5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact conf5_0_ok
  · exact conf5_1_ok
  · exact conf5_2_ok

def tbl5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 11, 19, 0, 2930), (7, 11, 21, 1, 2930), (7, 11, 22, 1, 2926), (7, 11, 25, 1, 2830), (7, 11, 26, 1, 2826), (7, 11, 28, 2, 2930), (7, 13, 19, 1, 2430), (7, 13, 21, 0, 2910),
  (7, 13, 22, 1, 2902), (7, 13, 25, 1, 2710), (7, 13, 26, 2, 2910), (7, 13, 28, 1, 2702), (7, 14, 19, 1, 2426), (7, 14, 21, 1, 2402), (7, 14, 22, 0, 2886), (7, 14, 25, 2, 2886),
  (7, 14, 26, 1, 2586), (7, 14, 28, 1, 2582), (7, 19, 25, 1, 2230), (7, 19, 26, 1, 2226), (7, 19, 28, 2, 2430), (7, 21, 25, 1, 2110), (7, 21, 26, 2, 2410), (7, 21, 28, 1, 2102),
  (7, 22, 25, 2, 2386), (7, 22, 26, 1, 1986), (7, 22, 28, 1, 1982), (7, 25, 26, 2, 1398), (7, 25, 28, 2, 898), (7, 26, 28, 2, 298), (11, 13, 19, 1, 1830), (11, 13, 21, 1, 1210),
  (11, 13, 22, 2, 2790), (11, 13, 25, 0, 2790), (11, 13, 26, 1, 2778), (11, 13, 28, 1, 2678), (11, 14, 19, 1, 1826), (11, 14, 21, 2, 2766), (11, 14, 22, 1, 586), (11, 14, 25, 1, 1778),
  (11, 14, 26, 0, 2766), (11, 14, 28, 1, 2558), (11, 19, 21, 1, 1730), (11, 19, 22, 1, 1726), (11, 19, 28, 2, 1830), (11, 21, 22, 2, 2022), (11, 21, 25, 1, 1490), (11, 21, 26, 2, 1766),
  (11, 21, 28, 2, 1022), (11, 22, 25, 2, 1790), (11, 22, 26, 1, 1366), (11, 22, 28, 2, 422), (11, 25, 28, 1, 1478), (11, 26, 28, 1, 1358), (13, 14, 19, 2, 2642), (13, 14, 21, 1, 1202),
  (13, 14, 22, 1, 582), (13, 14, 25, 1, 1178), (13, 14, 26, 1, 558), (13, 14, 28, 0, 2642), (13, 19, 21, 1, 1110), (13, 19, 22, 2, 2146), (13, 19, 25, 1, 990), (13, 19, 26, 2, 1646),
  (13, 19, 28, 2, 1142), (13, 21, 22, 1, 1102), (13, 21, 26, 2, 1210), (13, 22, 25, 2, 1190), (13, 22, 26, 2, 446), (13, 22, 28, 1, 742), (13, 25, 26, 1, 978), (13, 26, 28, 1, 738),
  (14, 19, 21, 2, 2170), (14, 19, 22, 1, 486), (14, 19, 25, 2, 1670), (14, 19, 26, 1, 366), (14, 19, 28, 2, 542), (14, 21, 22, 1, 482), (14, 21, 25, 2, 1070), (14, 21, 26, 2, 566),
  (14, 21, 28, 1, 242), (14, 22, 25, 2, 586), (14, 25, 26, 1, 358), (14, 25, 28, 1, 238), (19, 21, 25, 0, 2170), (19, 21, 26, 1, 2154), (19, 21, 28, 1, 2054), (19, 22, 25, 1, 1654),
  (19, 22, 26, 0, 2146), (19, 22, 28, 1, 1934), (19, 25, 28, 1, 1454), (19, 26, 28, 1, 1334), (21, 22, 25, 1, 1054), (21, 22, 26, 1, 434), (21, 22, 28, 0, 2022), (21, 25, 26, 1, 954),
  (21, 26, 28, 1, 714), (22, 25, 26, 1, 334), (22, 25, 28, 1, 214), (25, 26, 28, 0, 1398)
]

private theorem chk5_ok : checkAll3 5 CS5 tbl5 = true := by decide +kernel

def CS6 : List Conf := [
  { G := [7, 11, 49], ws := [10, 8, 6, 6, 5, 5], al := 2, be := 40, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(4, 4, 9), (2, 4, 17), (2, 4, 42), (3, 4, 50), (1, 8, 22), (1, 12, 17), (2, 16, 38), (2, 18, 36), (2, 18, 40), (1, 22, 52), (6, 24, 34), (1, 24, 52), (2, 33, 34), (2, 33, 36), (3, 44, 52)] [(4, 3, 11), (5, 4, 11), (12, 4, 49), (8, 5, 7), (12, 6, 49), (15, 8, 7), (4, 8, 11), (8, 8, 49), (4, 9, 49), (12, 10, 49), (15, 12, 49), (28, 16, 11), (7, 17, 7), (10, 18, 49), (11, 20, 7), (7, 20, 11), (11, 24, 7), (2, 26, 7), (10, 27, 7), (6, 28, 49), (18, 32, 7), (12, 32, 11), (6, 33, 11), (6, 34, 49), (14, 36, 11), (16, 40, 7), (3, 44, 49), (12, 48, 7), (8, 48, 11), (1, 50, 7), (3, 52, 7), (8, 56, 11)]) (.leaf 1 [(6, 2, 17), (6, 2, 33), (6, 2, 44), (4, 2, 52), (8, 2, 56), (4, 3, 20), (10, 4, 10), (4, 4, 56), (2, 4, 57), (4, 5, 8), (2, 5, 20), (2, 5, 24), (12, 6, 24), (2, 8, 33), (8, 8, 48), (2, 9, 20), (6, 9, 36), (2, 10, 36), (10, 14, 48), (30, 15, 16), (12, 15, 32), (14, 15, 34), (2, 22, 56), (2, 26, 36), (2, 30, 48), (2, 33, 36), (2, 36, 42), (2, 38, 56), (4, 50, 52)] [(112, 2, 7), (8, 2, 11), (44, 2, 49), (12, 4, 49), (76, 7, 11), (28, 7, 49), (14, 8, 49), (16, 12, 49), (4, 17, 7), (14, 18, 11), (10, 20, 7), (4, 24, 11), (6, 28, 49), (18, 32, 7), (4, 36, 11), (18, 40, 11), (28, 51, 11)])) (.leaf 1 [(6, 1, 18), (2, 1, 20), (3, 1, 24), (11, 1, 28), (3, 1, 36), (2, 1, 40), (5, 1, 44), (2, 2, 33), (6, 2, 52), (4, 3, 33), (7, 4, 8), (4, 4, 9), (2, 4, 10), (1, 4, 25), (2, 4, 48), (8, 5, 40), (10, 6, 8), (2, 6, 26), (5, 8, 20), (2, 8, 38), (4, 8, 52), (8, 10, 20), (2, 10, 48), (12, 14, 48), (30, 15, 16), (12, 15, 32), (3, 15, 33), (2, 22, 48), (1, 37, 40), (4, 40, 50), (2, 42, 48)] [(101, 1, 7), (8, 1, 11), (28, 1, 49), (16, 2, 49), (12, 4, 49), (65, 7, 11), (28, 7, 49), (4, 9, 49), (23, 12, 49), (7, 17, 7), (3, 17, 11), (8, 18, 7), (3, 20, 7), (15, 24, 11), (18, 32, 7), (1, 33, 11), (14, 34, 11), (15, 36, 11), (3, 40, 11), (1, 44, 49), (28, 49, 11), (8, 56, 49)])) (.split 1 (.split 19 (.split 2 (.leaf 1 [(6, 4, 8), (2, 4, 9), (2, 4, 17), (2, 4, 26), (2, 4, 33), (2, 4, 42), (2, 5, 8), (6, 5, 24), (8, 6, 48), (4, 6, 56), (2, 8, 17), (2, 8, 22), (2, 8, 33), (2, 8, 38), (1, 9, 28), (5, 9, 36), (4, 10, 48), (8, 10, 52), (30, 15, 16), (30, 15, 32), (5, 18, 28), (1, 18, 56), (6, 33, 34), (3, 34, 56), (6, 44, 48)] [(116, 0, 7), (8, 0, 11), (28, 0, 49), (4, 3, 49), (12, 4, 49), (80, 7, 11), (28, 7, 49), (12, 8, 49), (22, 12, 49), (6, 17, 11), (8, 18, 49), (18, 20, 7), (12, 24, 11), (5, 34, 7), (13, 36, 7), (18, 40, 11), (28, 49, 11), (4, 50, 49), (2, 60, 49)]) (.leaf 1 [(4, 2, 8), (10, 2, 17), (10, 2, 28), (6, 2, 33), (8, 2, 52), (4, 3, 18), (6, 4, 24), (2, 4, 33), (4, 4, 48), (4, 4, 56), (4, 5, 8), (4, 5, 40), (12, 6, 8), (2, 9, 20), (2, 9, 24), (10, 10, 36), (2, 10, 48), (4, 10, 52), (12, 14, 48), (30, 15, 16), (30, 15, 32), (2, 22, 40), (2, 26, 38), (2, 42, 48), (4, 50, 56)] [(116, 0, 7), (8, 0, 11), (28, 0, 49), (16, 2, 49), (12, 4, 49), (80, 7, 11), (28, 7, 49), (8, 8, 49), (4, 9, 49), (16, 12, 49), (2, 18, 7), (8, 18, 11), (16, 20, 7), (10, 24, 11), (2, 28, 49), (2, 33, 11), (10, 34, 7), (4, 34, 11), (8, 36, 7), (12, 40, 11), (6, 44, 49), (28, 49, 11)])) (.leaf 1 [(2, 2, 33), (4, 2, 40), (2, 2, 44), (8, 2, 56), (4, 3, 34), (6, 4, 42), (8, 4, 58), (4, 5, 8), (4, 5, 24), (4, 6, 24), (8, 6, 48), (2, 8, 38), (2, 9, 20), (6, 9, 36), (4, 10, 20), (8, 10, 52), (18, 11, 19), (4, 12, 50), (30, 15, 19), (30, 15, 32), (2, 17, 20), (2, 17, 24), (6, 17, 28), (4, 18, 24), (2, 18, 40), (16, 19, 49), (10, 20, 57), (2, 22, 24), (2, 24, 53), (6, 26, 48), (2, 33, 36), (1, 33, 40), (4, 44, 48)] [(116, 0, 7), (26, 0, 11), (44, 0, 49), (14, 4, 49), (80, 7, 11), (28, 7, 49), (22, 8, 49), (12, 12, 49), (18, 19, 7), (5, 33, 11), (8, 34, 7), (2, 34, 11), (10, 36, 7), (11, 40, 11), (28, 49, 11)])) (.split 4 (.split 5 (.leaf 1 [(6, 1, 18), (2, 1, 20), (2, 1, 24), (2, 1, 34), (2, 1, 36), (2, 1, 40), (4, 1, 44), (6, 2, 8), (2, 2, 20), (4, 3, 34), (12, 6, 56), (2, 8, 38), (4, 8, 48), (4, 8, 52), (8, 9, 36), (10, 10, 20), (8, 10, 48), (30, 15, 16), (12, 15, 32), (4, 22, 48), (4, 50, 52)] [(98, 0, 7), (8, 0, 11), (28, 0, 49), (16, 2, 49), (62, 7, 11), (28, 7, 49), (12, 8, 49), (16, 12, 49), (10, 17, 7), (8, 18, 7), (4, 20, 49), (16, 24, 11), (2, 26, 11), (6, 28, 49), (8, 32, 7), (10, 32, 11), (10, 33, 7), (8, 34, 11), (8, 36, 49), (16, 40, 7), (2, 42, 7), (2, 44, 49), (28, 49, 11)]) (.leaf 1 [(6, 1, 18), (16, 1, 20), (2, 1, 24), (2, 1, 28), (6, 1, 34), (2, 1, 36), (2, 1, 40), (4, 2, 28), (6, 2, 44), (1, 2, 48), (1, 2, 56), (14, 5, 8), (12, 5, 24), (14, 5, 40), (1, 5, 56), (8, 6, 48), (4, 6, 56), (2, 8, 22), (8, 9, 53), (6, 10, 48), (6, 10, 52), (2, 12, 18), (1, 12, 26), (4, 12, 48), (5, 12, 50), (16, 15, 16), (30, 15, 32), (1, 26, 48), (2, 38, 56), (2, 42, 52)] [(102, 0, 7), (8, 0, 11), (28, 0, 49), (12, 2, 49), (4, 3, 49), (20, 5, 49), (66, 7, 11), (28, 7, 49), (12, 8, 49), (5, 12, 49), (10, 13, 49), (14, 16, 11), (10, 17, 7), (6, 18, 7), (2, 20, 7), (14, 21, 11), (4, 24, 11), (10, 33, 11), (2, 34, 7), (6, 34, 11), (16, 36, 7), (2, 40, 11), (28, 49, 11)])) (.split 2 (.leaf 1 [(4, 1, 4), (6, 1, 18), (6, 1, 28), (6, 1, 34), (2, 1, 36), (10, 1, 40), (6, 1, 44), (16, 4, 8), (4, 4, 9), (2, 4, 17), (2, 4, 26), (8, 4, 41), (2, 4, 42), (4, 4, 56), (8, 5, 24), (4, 5, 56), (4, 6, 12), (8, 6, 48), (4, 9, 24), (4, 10, 48), (8, 10, 52), (6, 12, 18), (2, 12, 22), (4, 14, 48), (30, 15, 16), (12, 15, 32)] [(98, 0, 7), (8, 0, 11), (28, 0, 49), (4, 3, 49), (12, 4, 49), (62, 7, 11), (28, 7, 49), (12, 8, 49), (20, 12, 49), (8, 17, 11), (2, 18, 11), (18, 20, 7), (6, 24, 11), (2, 25, 11), (18, 32, 7), (10, 33, 11), (8, 34, 49), (16, 36, 11), (2, 38, 11), (8, 40, 11), (28, 49, 11), (4, 50, 49)]) (.leaf 1 [(14, 1, 4), (4, 1, 12), (2, 1, 20), (2, 1, 24), (6, 1, 28), (2, 1, 36), (2, 1, 40), (14, 2, 4), (6, 2, 17), (6, 2, 33), (6, 2, 44), (4, 2, 56), (4, 4, 10), (2, 4, 26), (2, 4, 42), (4, 4, 56), (8, 5, 24), (14, 5, 40), (8, 6, 8), (8, 6, 24), (2, 6, 40), (8, 6, 48), (4, 8, 50), (4, 8, 53), (8, 9, 53), (8, 10, 52), (12, 14, 48), (30, 15, 16), (30, 15, 32)] [(116, 0, 7), (8, 0, 11), (28, 0, 49), (16, 2, 49), (24, 4, 49), (80, 7, 11), (28, 7, 49), (12, 8, 49), (12, 12, 49), (4, 17, 11), (14, 18, 11), (16, 20, 7), (2, 22, 7), (4, 33, 11), (14, 34, 11), (16, 36, 7), (2, 38, 7), (28, 49, 11)])))) },
  { G := [7, 25, 42], ws := [2, 2, 1, 2, 1, 1], al := 2, be := 9, c := .split 0 (.split 1 (.leaf 2 [(1, 10, 18), (2, 12, 18), (2, 12, 56), (2, 17, 18), (2, 17, 52), (2, 22, 28), (1, 34, 49), (2, 37, 44), (2, 50, 52)] [(2, 2, 7), (8, 2, 25), (2, 3, 42), (6, 4, 25), (8, 4, 42), (6, 5, 42), (6, 6, 25), (10, 8, 7), (2, 9, 42), (1, 10, 25), (2, 12, 7), (2, 15, 25), (4, 16, 7), (2, 16, 25), (8, 16, 42), (2, 17, 42), (1, 18, 25), (10, 20, 42), (2, 21, 7), (6, 24, 7), (4, 32, 7), (6, 32, 25), (4, 32, 42), (6, 33, 42), (5, 34, 25), (10, 36, 25), (2, 38, 7), (6, 40, 7), (2, 42, 25), (2, 46, 7), (8, 48, 7), (2, 48, 42), (1, 49, 42), (2, 52, 7), (4, 58, 25)]) (.leaf 1 [(1, 1, 2), (1, 1, 10), (2, 1, 34), (1, 1, 40), (2, 3, 8), (1, 4, 49), (1, 5, 12), (2, 5, 40), (1, 6, 8), (1, 6, 24), (1, 6, 28), (2, 16, 32), (1, 16, 35), (2, 17, 18), (1, 17, 34), (1, 18, 24), (1, 20, 56), (1, 22, 24), (1, 23, 52), (1, 33, 50), (1, 37, 44), (1, 38, 52)] [(15, 1, 7), (1, 1, 25), (12, 1, 42), (4, 2, 25), (3, 4, 25), (3, 4, 42), (7, 7, 25), (7, 7, 42), (2, 8, 7), (1, 9, 7), (2, 12, 7), (4, 16, 7), (1, 19, 25), (4, 20, 42), (3, 32, 7), (1, 32, 25), (1, 32, 42), (2, 33, 25), (5, 36, 25), (7, 43, 25), (4, 48, 7), (3, 48, 42), (1, 52, 42)])) (.leaf 1 [(1, 1, 10), (1, 2, 9), (1, 3, 8), (1, 4, 32), (1, 5, 8), (1, 5, 40), (1, 5, 44), (1, 6, 8), (2, 6, 24), (1, 16, 38), (1, 17, 18), (1, 17, 34), (1, 17, 50), (1, 18, 24), (1, 20, 56), (1, 21, 32), (1, 22, 28), (1, 33, 34), (1, 33, 40), (1, 34, 49), (1, 36, 58), (1, 37, 40)] [(15, 0, 7), (1, 0, 25), (8, 0, 42), (4, 1, 42), (4, 2, 25), (3, 4, 25), (3, 4, 42), (7, 7, 25), (7, 7, 42), (2, 8, 7), (3, 12, 7), (3, 16, 7), (3, 16, 42), (1, 18, 25), (4, 20, 42), (3, 32, 7), (1, 32, 25), (1, 33, 42), (5, 36, 25), (7, 42, 25), (2, 48, 7), (2, 48, 25), (1, 48, 42), (3, 52, 7)]) }
]

private theorem conf6_0_ok : (CS6[0]!).ok 6 = true := by decide +kernel
private theorem conf6_1_ok : (CS6[1]!).ok 6 = true := by decide +kernel
private theorem CS6_ok : ∀ c ∈ CS6, c.ok 6 = true := by
  intro c hc; simp only [CS6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact conf6_0_ok
  · exact conf6_1_ok

def tbl6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 11, 49, 0, 44790), (7, 11, 50, 0, 44785), (7, 13, 49, 0, 44760), (7, 13, 52, 0, 44750), (7, 14, 50, 0, 44725), (7, 14, 52, 0, 44720), (7, 19, 41, 0, 43710), (7, 19, 42, 0, 43705),
  (7, 21, 41, 0, 43680), (7, 21, 44, 0, 43670), (7, 22, 42, 0, 43645), (7, 22, 44, 0, 43640), (7, 25, 35, 0, 36150), (7, 25, 37, 0, 36120), (7, 25, 41, 0, 18090), (7, 25, 42, 1, 44790),
  (7, 25, 44, 1, 44760), (7, 25, 49, 0, 18060), (7, 25, 50, 1, 43710), (7, 25, 52, 1, 43680), (7, 26, 35, 0, 36145), (7, 26, 38, 0, 36085), (7, 26, 41, 1, 38310), (7, 26, 42, 0, 16795),
  (7, 26, 44, 1, 44725), (7, 26, 49, 1, 30750), (7, 26, 50, 0, 16765), (7, 26, 52, 1, 43645), (7, 28, 37, 0, 36110), (7, 28, 38, 0, 36080), (7, 28, 41, 1, 38280), (7, 28, 42, 1, 38245),
  (7, 28, 44, 0, 9020), (7, 28, 49, 1, 30720), (7, 28, 50, 1, 30685), (7, 28, 52, 0, 8990), (7, 41, 49, 0, 17850), (7, 41, 50, 1, 36150), (7, 41, 52, 1, 36120), (7, 42, 49, 1, 29670),
  (7, 42, 50, 0, 16555), (7, 42, 52, 1, 36085), (7, 44, 49, 1, 29640), (7, 44, 50, 1, 29605), (7, 44, 52, 0, 8780), (11, 13, 49, 0, 44550), (11, 13, 56, 0, 44535), (11, 14, 50, 0, 44515),
  (11, 14, 56, 0, 44505), (11, 19, 37, 0, 42450), (11, 19, 38, 0, 42445), (11, 21, 35, 0, 34890), (11, 21, 37, 0, 25860), (11, 21, 38, 1, 44610), (11, 21, 41, 0, 34830), (11, 21, 44, 1, 40980),
  (11, 21, 49, 0, 25800), (11, 21, 50, 1, 42450), (11, 21, 56, 1, 42390), (11, 22, 35, 0, 34885), (11, 22, 37, 1, 38130), (11, 22, 38, 0, 24565), (11, 22, 42, 0, 34795), (11, 22, 44, 1, 39685),
  (11, 22, 49, 1, 23010), (11, 22, 50, 0, 24505), (11, 22, 56, 1, 42355), (11, 25, 37, 0, 42390), (11, 25, 44, 0, 42375), (11, 26, 38, 0, 42355), (11, 26, 44, 0, 42345), (11, 28, 37, 1, 33240),
  (11, 28, 38, 1, 31945), (11, 28, 41, 0, 34815), (11, 28, 42, 0, 34785), (11, 28, 44, 0, 9015), (11, 28, 49, 1, 22950), (11, 28, 50, 1, 22915), (11, 28, 56, 0, 8955), (11, 37, 49, 0, 25590),
  (11, 37, 50, 1, 34890), (11, 37, 56, 1, 34830), (11, 38, 49, 1, 21930), (11, 38, 50, 0, 24295), (11, 38, 56, 1, 34795), (11, 44, 49, 1, 21870), (11, 44, 50, 1, 21835), (11, 44, 56, 0, 8745),
  (13, 14, 52, 0, 44300), (13, 14, 56, 0, 44295), (13, 19, 35, 0, 27150), (13, 19, 37, 0, 33600), (13, 19, 38, 1, 43350), (13, 19, 41, 0, 33570), (13, 19, 42, 1, 42270), (13, 19, 49, 0, 27060),
  (13, 19, 52, 1, 41160), (13, 19, 56, 1, 41130), (13, 21, 35, 0, 41160), (13, 21, 38, 0, 41150), (13, 22, 35, 1, 35610), (13, 22, 37, 0, 33590), (13, 22, 38, 0, 24560), (13, 22, 42, 1, 7285),
  (13, 22, 44, 0, 33500), (13, 22, 49, 1, 15240), (13, 22, 52, 0, 24470), (13, 22, 56, 1, 41060), (13, 25, 35, 0, 41130), (13, 25, 42, 0, 41115), (13, 26, 35, 1, 34530), (13, 26, 38, 1, 6025),
  (13, 26, 41, 0, 33555), (13, 26, 42, 0, 16785), (13, 26, 44, 0, 33495), (13, 26, 49, 1, 15210), (13, 26, 52, 1, 15140), (13, 26, 56, 0, 16695), (13, 28, 38, 0, 41060), (13, 28, 42, 0, 41055),
  (13, 35, 49, 0, 26850), (13, 35, 52, 1, 33600), (13, 35, 56, 1, 33570), (13, 38, 49, 1, 14160), (13, 38, 52, 0, 24260), (13, 38, 56, 1, 33500), (13, 42, 49, 1, 14130), (13, 42, 52, 1, 14060),
  (13, 42, 56, 0, 16485), (14, 19, 35, 0, 27145), (14, 19, 37, 1, 30390), (14, 19, 38, 0, 32305), (14, 19, 41, 1, 22830), (14, 19, 42, 0, 32275), (14, 19, 50, 0, 27025), (14, 19, 52, 1, 39865),
  (14, 19, 56, 1, 39835), (14, 21, 35, 1, 29130), (14, 21, 37, 0, 25850), (14, 21, 38, 0, 32300), (14, 21, 41, 1, 15060), (14, 21, 44, 0, 32240), (14, 21, 50, 1, 7465), (14, 21, 52, 0, 25730),
  (14, 21, 56, 1, 39800), (14, 22, 35, 0, 39865), (14, 22, 37, 0, 39860), (14, 25, 35, 1, 21570), (14, 25, 37, 1, 13800), (14, 25, 41, 0, 18075), (14, 25, 42, 0, 32265), (14, 25, 44, 0, 32235),
  (14, 25, 50, 1, 7435), (14, 25, 52, 1, 7400), (14, 25, 56, 0, 17955), (14, 26, 35, 0, 39835), (14, 26, 41, 0, 39825), (14, 28, 37, 0, 39800), (14, 28, 41, 0, 39795), (14, 35, 50, 0, 26815),
  (14, 35, 52, 1, 32305), (14, 35, 56, 1, 32275), (14, 37, 50, 1, 6385), (14, 37, 52, 0, 25520), (14, 37, 56, 1, 32240), (14, 41, 50, 1, 6355), (14, 41, 52, 1, 6320), (14, 41, 56, 0, 17745),
  (19, 21, 41, 0, 43260), (19, 21, 56, 0, 43240), (19, 22, 42, 0, 43225), (19, 22, 56, 0, 43210), (19, 25, 37, 0, 42180), (19, 25, 52, 0, 42160), (19, 26, 38, 0, 42145), (19, 26, 52, 0, 42130),
  (19, 28, 37, 1, 25680), (19, 28, 38, 1, 24385), (19, 28, 41, 1, 17910), (19, 28, 42, 1, 16615), (19, 28, 49, 0, 27040), (19, 28, 50, 0, 27010), (19, 28, 52, 0, 8980), (19, 28, 56, 0, 8950),
  (19, 37, 41, 0, 33150), (19, 37, 42, 1, 27150), (19, 37, 56, 1, 27060), (19, 38, 41, 1, 20670), (19, 38, 42, 0, 31855), (19, 38, 56, 1, 27025), (19, 41, 52, 1, 20580), (19, 42, 52, 1, 20545),
  (19, 52, 56, 0, 8530), (21, 22, 44, 0, 43010), (21, 22, 56, 0, 43000), (21, 25, 35, 0, 40920), (21, 25, 50, 0, 40900), (21, 26, 35, 1, 26970), (21, 26, 38, 1, 4945), (21, 26, 41, 1, 11430),
  (21, 26, 44, 1, 8840), (21, 26, 49, 0, 25780), (21, 26, 50, 0, 16750), (21, 26, 52, 0, 25720), (21, 26, 56, 0, 16690), (21, 28, 38, 0, 40850), (21, 28, 50, 0, 40840), (21, 35, 41, 0, 34410),
  (21, 35, 44, 1, 25860), (21, 35, 56, 1, 25800), (21, 38, 41, 1, 12900), (21, 38, 44, 0, 31820), (21, 38, 56, 1, 25730), (21, 41, 50, 1, 12840), (21, 44, 50, 1, 12770), (21, 50, 56, 0, 16270),
  (22, 25, 35, 1, 20490), (22, 25, 37, 1, 12720), (22, 25, 42, 1, 3655), (22, 25, 44, 1, 2360), (22, 25, 49, 0, 18040), (22, 25, 50, 0, 24490), (22, 25, 52, 0, 24460), (22, 25, 56, 0, 17950),
  (22, 26, 35, 0, 39625), (22, 26, 49, 0, 39610), (22, 28, 37, 0, 39590), (22, 28, 49, 0, 39580), (22, 35, 42, 0, 34375), (22, 35, 44, 1, 24565), (22, 35, 56, 1, 24505), (22, 37, 42, 1, 5125),
  (22, 37, 44, 0, 33080), (22, 37, 56, 1, 24470), (22, 42, 49, 1, 5065), (22, 44, 49, 1, 5030), (22, 49, 56, 0, 17530), (25, 26, 44, 0, 41715), (25, 26, 52, 0, 41710), (25, 28, 42, 0, 40635),
  (25, 28, 50, 0, 40630), (25, 35, 37, 0, 35490), (25, 35, 44, 1, 18090), (25, 35, 52, 1, 18060), (25, 37, 42, 1, 11610), (25, 37, 50, 1, 11580), (25, 42, 44, 0, 31605), (25, 42, 52, 1, 17955),
  (25, 44, 50, 1, 11475), (25, 50, 52, 0, 23830), (26, 28, 41, 0, 39375), (26, 28, 49, 0, 39370), (26, 35, 38, 0, 35455), (26, 35, 44, 1, 16795), (26, 35, 52, 1, 16765), (26, 38, 41, 1, 3835),
  (26, 38, 49, 1, 3805), (26, 41, 44, 0, 32865), (26, 41, 52, 1, 16695), (26, 44, 49, 1, 3735), (26, 49, 52, 0, 25090), (28, 37, 38, 0, 35240), (28, 37, 42, 1, 9020), (28, 37, 50, 1, 8990),
  (28, 38, 41, 1, 2540), (28, 38, 49, 1, 2510), (28, 41, 42, 0, 33945), (28, 41, 50, 1, 8955), (28, 42, 49, 1, 2475), (28, 49, 50, 0, 26170), (35, 37, 56, 0, 35465), (35, 38, 56, 0, 35435),
  (35, 41, 52, 0, 34385), (35, 42, 52, 0, 34355), (35, 44, 49, 0, 26825), (35, 44, 50, 0, 26795), (35, 44, 52, 0, 8765), (35, 44, 56, 0, 8735), (35, 52, 56, 0, 8525), (37, 38, 56, 0, 35225),
  (37, 41, 50, 0, 33125), (37, 42, 49, 0, 25565), (37, 42, 50, 0, 16535), (37, 42, 52, 0, 25505), (37, 42, 56, 0, 16475), (37, 44, 50, 0, 33065), (37, 50, 56, 0, 16265), (38, 41, 49, 0, 17825),
  (38, 41, 50, 0, 24275), (38, 41, 52, 0, 24245), (38, 41, 56, 0, 17735), (38, 42, 49, 0, 31835), (38, 44, 49, 0, 31805), (38, 49, 56, 0, 17525), (41, 42, 52, 0, 33935), (41, 44, 50, 0, 32855),
  (41, 50, 52, 0, 23825), (42, 44, 49, 0, 31595), (42, 49, 52, 0, 25085), (44, 49, 50, 0, 26165)
]

private theorem chk6_ok : checkAll3 6 CS6 tbl6 = true := by decide +kernel

private lemma sort3_case (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ y0 y1 y2 : ℕ, y0 < y1 ∧ y1 < y2 ∧
      ((y0 = a ∧ y1 = b ∧ y2 = c) ∨ (y0 = a ∧ y1 = c ∧ y2 = b) ∨
       (y0 = b ∧ y1 = a ∧ y2 = c) ∨ (y0 = b ∧ y1 = c ∧ y2 = a) ∨
       (y0 = c ∧ y1 = a ∧ y2 = b) ∨ (y0 = c ∧ y1 = b ∧ y2 = a)) := by
  rcases lt_trichotomy a b with h1 | rfl | h1
  · rcases lt_trichotomy a c with h2 | rfl | h2
    · rcases lt_trichotomy b c with h3 | rfl | h3
      · exact ⟨a, b, c, h1, h3, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact absurd rfl hbc
      · exact ⟨a, c, b, h2, h3, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact absurd rfl hac
    · exact ⟨c, a, b, h2, h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · exact absurd rfl hab
  · rcases lt_trichotomy b c with h2 | rfl | h2
    · rcases lt_trichotomy a c with h3 | rfl | h3
      · exact ⟨b, a, c, h1, h3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact absurd rfl hac
      · exact ⟨b, c, a, h2, h3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    · exact absurd rfl hbc
    · exact ⟨c, b, a, h2, h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

private lemma prove_for_K {m K : ℕ} (CS : List Conf) (tbl : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hCS : ∀ c ∈ CS, c.ok K = true) (hchk : checkAll3 K CS tbl = true)
    (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (cA : A.card = 3) (cB : B.card = 3) (cC : C.card = 3)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hU : (A ∪ B ∪ C).card = K)
    (hiAB : (A ∩ B).Nonempty) (hiAC : (A ∩ C).Nonempty) (hiBC : (B ∩ C).Nonempty) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  obtain ⟨e, he⟩ := coordinates (A ∪ B ∪ C) hU
  have sA : A ⊆ univ.map e := by rw [he]; exact subset_union_left.trans subset_union_left
  have sB : B ⊆ univ.map e := by rw [he]; exact subset_union_right.trans subset_union_left
  have sC : C ⊆ univ.map e := by rw [he]; exact subset_union_right
  obtain ⟨xa, hxa, hda⟩ := mem_image.mp (dec_image K ▸ mem_univ (pull e A))
  obtain ⟨xb, hxb, hdb⟩ := mem_image.mp (dec_image K ▸ mem_univ (pull e B))
  obtain ⟨xc, hxc, hdc⟩ := mem_image.mp (dec_image K ▸ mem_univ (pull e C))
  rw [mem_range] at hxa hxb hxc
  have hmA : (dec K xa).map e = A := by rw [hda]; exact map_pull_eq e sA
  have hmB : (dec K xb).map e = B := by rw [hdb]; exact map_pull_eq e sB
  have hmC : (dec K xc).map e = C := by rw [hdc]; exact map_pull_eq e sC
  have xab : xa ≠ xb := fun h => hAB (by rw [← hmA, ← hmB, h])
  have xac : xa ≠ xc := fun h => hAC (by rw [← hmA, ← hmC, h])
  have xbc : xb ≠ xc := fun h => hBC (by rw [← hmB, ← hmC, h])
  have ca : (dec K xa).card = 3 := by rw [← card_map e, hmA, cA]
  have cb : (dec K xb).card = 3 := by rw [← card_map e, hmB, cB]
  have cc : (dec K xc).card = 3 := by rw [← card_map e, hmC, cC]
  have hcov_dec : dec K (xa ||| xb ||| xc) = univ := by
    rw [dec_or, dec_or]
    apply eq_univ_of_forall
    intro i
    have hi : e i ∈ A ∪ B ∪ C := by rw [← he]; exact mem_map_of_mem e (mem_univ i)
    rw [← hmA, ← hmB, ← hmC] at hi
    simpa only [mem_union, mem_map, e.injective.eq_iff, exists_eq_right] using hi
  have hcov_x : xa ||| xb ||| xc = 2 ^ K - 1 := by
    apply dec_inj
    · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hxa hxb) hxc
    · exact Nat.sub_lt (Nat.two_pow_pos K) Nat.one_pos
    · rw [hcov_dec, dec_top]
  have inter_nz : ∀ x y : ℕ, ((dec K x).map e ∩ (dec K y).map e).Nonempty → x &&& y ≠ 0 := by
    intro x y hne hzero
    obtain ⟨w, hw⟩ := hne
    rw [mem_inter, mem_map, mem_map] at hw
    obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩ := hw
    have hij' : j = i := e.injective hij
    rw [← hij'] at hi
    have hmem : j ∈ dec K (x &&& y) := by rw [dec_and, mem_inter]; exact ⟨hi, hj⟩
    rw [hzero] at hmem
    simp [mem_dec] at hmem
  have hxab := inter_nz xa xb (by rwa [hmA, hmB])
  have hxac := inter_nz xa xc (by rwa [hmA, hmC])
  have hxbc := inter_nz xb xc (by rwa [hmB, hmC])
  obtain ⟨y0, y1, y2, ho0, ho1, hperm⟩ := sort3_case xa xb xc xab xac xbc
  have hy_props : y0 < 2 ^ K ∧ y1 < 2 ^ K ∧ y2 < 2 ^ K ∧
      (dec K y0).card = 3 ∧ (dec K y1).card = 3 ∧ (dec K y2).card = 3 ∧
      y0 ||| y1 ||| y2 = 2 ^ K - 1 ∧ y0 &&& y1 ≠ 0 ∧ y0 &&& y2 ≠ 0 ∧ y1 &&& y2 ≠ 0 ∧
      (dec K y0).map e ∈ F ∧ (dec K y1).map e ∈ F ∧ (dec K y2).map e ∈ F := by
    rcases hperm with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
        ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · rw [e0, e1, e2]; exact ⟨hxa, hxb, hxc, ca, cb, cc, hcov_x, hxab, hxac, hxbc, hmA ▸ hA, hmB ▸ hB, hmC ▸ hC⟩
    · rw [e0, e1, e2]
      refine ⟨hxa, hxc, hxb, ca, cc, cb, ?_, hxac, hxab, ?_, hmA ▸ hA, hmC ▸ hC, hmB ▸ hB⟩
      · simpa only [Nat.or_assoc, Nat.or_comm xb xc] using hcov_x
      · rwa [Nat.and_comm]
    · rw [e0, e1, e2]
      refine ⟨hxb, hxa, hxc, cb, ca, cc, ?_, ?_, hxbc, hxac, hmB ▸ hB, hmA ▸ hA, hmC ▸ hC⟩
      · simpa only [Nat.or_comm xa xb] using hcov_x
      · rwa [Nat.and_comm]
    · rw [e0, e1, e2]
      refine ⟨hxb, hxc, hxa, cb, cc, ca, ?_, hxbc, ?_, ?_, hmB ▸ hB, hmC ▸ hC, hmA ▸ hA⟩
      · calc xb ||| xc ||| xa = xa ||| (xb ||| xc) := Nat.or_comm _ _
          _ = xa ||| xb ||| xc := (Nat.or_assoc _ _ _).symm
          _ = 2 ^ K - 1 := hcov_x
      · rwa [Nat.and_comm]
      · rwa [Nat.and_comm]
    · rw [e0, e1, e2]
      refine ⟨hxc, hxa, hxb, cc, ca, cb, ?_, ?_, ?_, hxab, hmC ▸ hC, hmA ▸ hA, hmB ▸ hB⟩
      · calc xc ||| xa ||| xb = xc ||| (xa ||| xb) := Nat.or_assoc _ _ _
          _ = xa ||| xb ||| xc := Nat.or_comm _ _
          _ = 2 ^ K - 1 := hcov_x
      · rwa [Nat.and_comm]
      · rwa [Nat.and_comm]
    · rw [e0, e1, e2]
      refine ⟨hxc, hxb, hxa, cc, cb, ca, ?_, ?_, ?_, ?_, hmC ▸ hC, hmB ▸ hB, hmA ▸ hA⟩
      · calc xc ||| xb ||| xa = xa ||| (xc ||| xb) := Nat.or_comm _ _
          _ = xa ||| (xb ||| xc) := by rw [Nat.or_comm xc xb]
          _ = xa ||| xb ||| xc := (Nat.or_assoc _ _ _).symm
          _ = 2 ^ K - 1 := hcov_x
      · rwa [Nat.and_comm]
      · rwa [Nat.and_comm]
      · rwa [Nat.and_comm]
  obtain ⟨hy0, hy1, hy2, hcy0, hcy1, hcy2, hcovy, hi01, hi02, hi12, hfy0, hfy1, hfy2⟩ := hy_props
  exact checkAll3_sound CS tbl hCS hchk F huc e y0 y1 y2 hy0 hy1 hy2 hcy0 hcy1 hcy2 ho0 ho1
    hcovy hi01 hi02 hi12 hfy0 hfy1 hfy2

lemma prove_h1 : 
    (∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C →
    (A ∪ B ∪ C).card ≤ 6 →
    (A ∩ B).Nonempty → (A ∩ C).Nonempty → (B ∩ C).Nonempty →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card) := by
  intro m F A B C huc hA hB hC cA cB cC hAB hAC hBC hU6 hiAB hiAC hiBC
  have hge4 : 4 ≤ (A ∪ B ∪ C).card := by
    by_contra! hlt
    have hAsub : A ⊆ A ∪ B ∪ C := subset_union_left.trans subset_union_left
    have hBsub : B ⊆ A ∪ B ∪ C := subset_union_right.trans subset_union_left
    have hAle := card_le_card hAsub
    have hU3 : (A ∪ B ∪ C).card = 3 := by omega
    have hAU : A = A ∪ B ∪ C := eq_of_subset_of_card_le hAsub (by omega)
    have hBU : B = A ∪ B ∪ C := eq_of_subset_of_card_le hBsub (by omega)
    exact hAB (hAU.trans hBU.symm)
  rcases (show (A ∪ B ∪ C).card = 4 ∨ (A ∪ B ∪ C).card = 5 ∨ (A ∪ B ∪ C).card = 6 by omega) with
    h4 | h5 | h6
  · exact prove_for_K CS4 tbl4 CS4_ok chk4_ok F A B C huc hA hB hC cA cB cC hAB hAC hBC h4 hiAB hiAC hiBC
  · exact prove_for_K CS5 tbl5 CS5_ok chk5_ok F A B C huc hA hB hC cA cB cC hAB hAC hBC h5 hiAB hiAC hiBC
  · exact prove_for_K CS6 tbl6 CS6_ok chk6_ok F A B C huc hA hB hC cA cB cC hAB hAC hBC h6 hiAB hiAC hiBC

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2a

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2b

open Finset

/-- A branch-and-bound certificate. A leaf holds a scale and integer multipliers for the join
inequalities `v i + v j - v (i ||| j) ≤ 1` and the push inequalities `v i ≤ v (i ||| g)`. -/
inductive Cert where
  | leaf (D : ℕ) (J P : List (ℕ × ℕ × ℕ))
  | split (i : ℕ) (a b : Cert)

def posP : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, _) :: r, x => (bif x == i then m else 0) + posP r x

def posJ : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i then m else 0) + (bif x == j then m else 0) + posJ r x

def pos (J P : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ := posJ J x + posP P x

def neg : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i ||| j then m else 0) + neg r x

def rhs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _, _) :: r => m + rhs r

def mem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: r, x => a == x || mem r x

lemma mem_iff (l : List ℕ) (x : ℕ) : mem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons a r ih => simp only [mem, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, @eq_comm ℕ a x]

def wt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: r, x => (x % 2) * a + wt r (x / 2)

/-- Total loss and total gain of the residual coefficients over the indices below `n`. -/
def loss (Z O : List ℕ) (p q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loss Z O p q n +
      (bif mem O n then q n else bif mem Z n then 0 else q n - p n)

def gain (O : List ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gain O p n + (bif mem O n then p n else 0)

def inJ (N : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, i, j) :: r => Nat.blt i N && Nat.blt j N && Nat.blt (i ||| j) N && inJ N r

def inG (G : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, _, g) :: r => mem G g && inG G r

def Cert.ok (N : ℕ) (G ws : List ℕ) (al be : ℕ) : Cert → List ℕ → List ℕ → Bool
  | .leaf D J P, Z, O =>
      inJ N J && inJ N P && inG G P &&
      Nat.blt (loss Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) N + rhs J)
        (D + gain O (fun x => D * (al * wt ws x) + pos J P x) N)
  | .split i a b, Z, O => a.ok N G ws al be (i :: Z) O && b.ok N G ws al be Z (i :: O)

lemma sum_ind (N i : ℕ) (hi : i < N) (m : ℕ) (v : ℕ → ℤ) :
    ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x = m * v i := by
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    have h : (b == i) = false := beq_eq_false_iff_ne.mpr hb
    simp [h]
  · intro h
    exact absurd (mem_range.mpr hi) h

lemma sum_push (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ P : List (ℕ × ℕ × ℕ), inJ N P = true → inG G P = true →
      ∑ x ∈ range N, ((posP P x : ℤ) - neg P x) * v x ≤ 0
  | [], _, _ => by simp [posP, neg]
  | (m, i, g) :: r, h, h' => by
      simp only [inJ, inG, Bool.and_eq_true, Nat.blt_eq, mem_iff] at h h'
      have ih := sum_push N G v push r h.2 h'.2
      have e : ∑ x ∈ range N, ((posP ((m, i, g) :: r) x : ℤ) - neg ((m, i, g) :: r) x) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| g then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((posP r x : ℤ) - neg r x) * v x := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (push g h'.1 i) (Int.natCast_nonneg m)
      linarith

lemma sum_rows (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) (P : List (ℕ × ℕ × ℕ))
    (hP : inJ N P = true) (hG : inG G P = true) :
    ∀ J : List (ℕ × ℕ × ℕ), inJ N J = true →
      ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x ≤ rhs J
  | [], _ => by simpa [pos, posJ, neg, rhs] using sum_push N G v push P hP hG
  | (m, i, j) :: r, h => by
      simp only [inJ, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := sum_rows N G v join push P hP hG r h.2
      have e : ∑ x ∈ range N,
            ((pos ((m, i, j) :: r) P x : ℤ) - (neg ((m, i, j) :: r) x + neg P x : ℕ)) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((bif x == j then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| j then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((pos r P x : ℤ) - (neg r x + neg P x : ℕ)) * v x := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N j h.1.1.2, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (join i j) (Int.natCast_nonneg m)
      simp only [rhs]
      push_cast at ih ⊢
      linarith

lemma sum_low (Z O : List ℕ) (p q : ℕ → ℕ) (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (hZ : ∀ i ∈ Z, v i = 0) (hO : ∀ i ∈ O, v i = 1) :
    ∀ n : ℕ, (gain O p n : ℤ) - loss Z O p q n ≤ ∑ x ∈ range n, ((p x : ℤ) - q x) * v x
  | 0 => by simp [gain, loss]
  | n + 1 => by
      have ih := sum_low Z O p q v bit hZ hO n
      rw [sum_range_succ]
      simp only [gain, loss, Nat.cast_add]
      cases h1 : mem O n
      · cases h2 : mem Z n
        · simp only [cond_false]
          rcases bit n with h | h <;> rw [h] <;> push_cast <;> omega
        · rw [hZ n ((mem_iff Z n).mp h2)]
          simp
          linarith
      · rw [hO n ((mem_iff O n).mp h1)]
        simp only [cond_true]
        linarith

lemma Cert.sound (N : ℕ) (G ws : List ℕ) (al be : ℕ) (v : ℕ → ℤ)
    (bit : ∀ i, v i = 0 ∨ v i = 1) (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ (c : Cert) (Z O : List ℕ), c.ok N G ws al be Z O = true →
      (∀ i ∈ Z, v i = 0) → (∀ i ∈ O, v i = 1) →
      0 ≤ ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x
  | .leaf D J P, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have a := sum_low Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) v bit hZ hO N
      have b := sum_rows N G v join push P h2 h3 J h1
      have e : ∑ x ∈ range N, (((D * (al * wt ws x) + pos J P x : ℕ) : ℤ) -
            ((D * be + (neg J x + neg P x) : ℕ) : ℤ)) * v x =
          D * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x +
          ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        push_cast
        ring
      rw [e] at a
      have h4' := (Nat.cast_lt (α := ℤ)).mpr h4
      push_cast at h4'
      by_contra! hneg
      have : (D : ℤ) * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x ≤ D * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg D)
      push_cast at a b
      linarith
  | .split i c d, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true] at h
      rcases bit i with hi | hi
      · exact Cert.sound N G ws al be v bit join push c _ _ h.1
          (by simpa using ⟨hi, hZ⟩) hO
      · exact Cert.sound N G ws al be v bit join push d _ _ h.2 hZ
          (by simpa using ⟨hi, hO⟩)

def dec (K x : ℕ) : Finset (Fin K) := univ.filter (fun a => x.testBit a.val)

lemma mem_dec {K x : ℕ} (a : Fin K) : a ∈ dec K x ↔ x.testBit a.val = true := by simp [dec]

lemma dec_or (K i j : ℕ) : dec K (i ||| j) = dec K i ∪ dec K j := by
  ext a
  simp [mem_dec]

lemma dec_inj {K x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K) (h : dec K x = dec K y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    simp only [mem_dec] at this
    exact Bool.eq_iff_iff.mpr this
  · have hK : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hK), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hK)]

lemma dec_image (K : ℕ) : (range (2 ^ K)).image (dec K) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn, card_range]
  · simp
  · intro x hx y hy h
    exact dec_inj (by simpa using hx) (by simpa using hy) h

lemma sum_dec (K : ℕ) (D : Finset (Finset (Fin K))) (s : Finset (Fin K) → ℤ) :
    ∑ U ∈ D, s U = ∑ x ∈ range (2 ^ K), s (dec K x) * (if dec K x ∈ D then (1 : ℤ) else 0) := by
  have h : ∑ U ∈ D, s U = ∑ U : Finset (Fin K), s U * (if U ∈ D then (1 : ℤ) else 0) := by
    simp [mul_ite]
  rw [h, ← dec_image K, sum_image]
  intro x hx y hy h
  exact dec_inj (by simpa using hx) (by simpa using hy) h

def pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

lemma mem_pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

lemma score_sum {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) :
    ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) =
      ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  have h : ∀ X ∈ F, (if e i ∈ X then (1 : ℤ) else -1) =
      2 * (if e i ∈ X then (1 : ℤ) else 0) - 1 := by
    intro X _
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

lemma local_criterion {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = univ.map e := ⟨_, rfl⟩
  have pos : 0 ≤ ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) := by
    have maps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_nonneg
    intro K _
    have inj : ∀ X ∈ F.filter (fun X => X \ B = K), ∀ Y ∈ F.filter (fun X => X \ B = K),
        pull e X = pull e Y → X = Y := by
      intro X hX Y hY h
      have hx := (mem_filter.mp hX).2
      have hy := (mem_filter.mp hY).2
      ext a
      by_cases ha : a ∈ B
      · rw [hB] at ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        rw [← mem_pull, ← mem_pull, h]
      · have h1 : a ∈ X \ B ↔ a ∈ Y \ B := by rw [hx, hy]
        simpa [ha] using h1
    have key := loc ((F.filter (fun X => X \ B = K)).image (pull e)) (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      obtain ⟨hYF, hYK⟩ := mem_filter.mp hY
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc X hXF Y hYF, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hYK, union_self]
      · ext i
        simp [mem_pull]) (by
      intro H hH U hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      have hz : H.map e \ B = ∅ := by
        rw [hB]
        exact sdiff_eq_empty_iff_subset.mpr (map_subset_map.mpr (subset_univ _))
      refine mem_image.mpr ⟨X ∪ H.map e, mem_filter.mpr ⟨huc X hXF _ hH, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hz, union_empty]
      · ext i
        simp [mem_pull])
    rw [sum_image inj] at key
    simpa only [mem_pull] using key
  by_contra! h
  rw [score_sum] at pos
  have up : ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) ≤ ∑ i, w i * (-1) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have := h (e i)
    omega
  rw [← sum_mul] at up
  linarith


def wf (ws : List ℕ) (i : ℕ) : ℕ := ws.getD i 0

structure Conf where
  G : List ℕ
  ws : List ℕ
  al : ℕ
  be : ℕ
  c : Cert

/-- The full check of one configuration on `K` points. -/
def Conf.ok (K : ℕ) (t : Conf) : Bool :=
  t.c.ok (2 ^ K) t.G t.ws t.al t.be [] [] &&
  (decide (0 < t.al) && decide (2 * t.be = t.al * ∑ i : Fin K, wf t.ws i) &&
    decide (0 < ∑ i : Fin K, wf t.ws i) &&
    (List.range (2 ^ K)).all fun x =>
      Nat.beq (wt t.ws x) (∑ i : Fin K, bif x.testBit i.val then wf t.ws i else 0))

lemma Conf.sound {m K : ℕ} (t : Conf) (ht : t.ok K = true) (F : Finset (Finset (Fin m)))
    (e : Fin K ↪ Fin m) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hG : ∀ g ∈ t.G, (dec K g).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  simp only [Conf.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨hc, ⟨⟨hal, hbe⟩, hwp⟩, hw⟩ := ht
  apply local_criterion F e (fun i => (wf t.ws i : ℤ)) (fun i => Int.natCast_nonneg _)
    (by exact_mod_cast hwp) huc
  intro D closed gens
  let v (i : ℕ) : ℤ := if dec K i ∈ D then 1 else 0
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join (i j) : v i + v j - v (i ||| j) ≤ 1 := by
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D <;> by_cases b : dec K j ∈ D
    · simp [a, b, closed _ a _ b]
    all_goals simp only [a, b, if_true, if_false]; split_ifs <;> omega
  have push : ∀ g ∈ t.G, ∀ i, v i ≤ v (i ||| g) := by
    intro g hg i
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D
    · simp [a, gens _ (hG g hg) _ a]
    · simp only [a, if_false]; split_ifs <;> omega
  have key := Cert.sound (2 ^ K) t.G t.ws t.al t.be v bit join push t.c [] [] hc (by simp) (by simp)
  rw [sum_dec]
  have e1 : ∀ x ∈ range (2 ^ K), (t.al : ℤ) * ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * (((t.al : ℤ) * wt t.ws x - t.be) * v x) := by
    intro x hx
    have h1 := Nat.eq_of_beq_eq_true (hw x (mem_range.mp hx))
    have h2 : ∑ i : Fin K, (wf t.ws i : ℤ) * (if i ∈ dec K x then (1 : ℤ) else -1) =
        2 * wt t.ws x - ∑ i : Fin K, (wf t.ws i : ℤ) := by
      rw [h1]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hb : x.testBit i.val = true
      · have h' : i ∈ dec K x := (mem_dec i).mpr hb
        simp only [h', hb, if_true, cond_true]
        ring
      · have h' : i ∉ dec K x := fun h => hb ((mem_dec i).mp h)
        simp only [Bool.not_eq_true] at hb
        simp only [h', hb, if_false, cond_false]
        push_cast
        ring
    have h3 : (2 : ℤ) * t.be = t.al * ∑ i : Fin K, (wf t.ws i : ℤ) := by exact_mod_cast hbe
    rw [h2]
    change _ * (_ * v x) = _
    linear_combination (v x) * h3
  have e2 : (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * ∑ x ∈ range (2 ^ K), ((t.al : ℤ) * wt t.ws x - t.be) * v x := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl e1
  have h5 : 0 ≤ (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) := by
    rw [e2]; linarith
  exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast hal)

/-! ### Four sets with sorted incidence columns -/

def bt (x j : ℕ) : ℕ := bif x.testBit j then 1 else 0

def cnt (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => (bif Nat.beq (x &&& q) 0 then 0 else 1) + cnt q r

def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: r, b :: s => Nat.beq a b && leq r s
  | _, _ => false

/-- `s` carries the generators `G` to rows of the column list `l`. -/
def carries (K : ℕ) (G l s : List ℕ) : Bool :=
  ((List.range K).all fun i => Nat.blt (s.getD i 0) K) &&
  ((List.range K).all fun y => (List.range K).any fun i => Nat.beq (s.getD i 0) y) &&
  G.all fun g => (List.range 4).any fun j => (List.range K).all fun i =>
    g.testBit i == (l.getD (s.getD i 0) 0).testBit j

def test (K : ℕ) (T : List (List ℕ × ℕ × List ℕ)) (CS : List Conf) (req : List (ℕ × ℕ))
    (l : List ℕ) : Bool :=
  (req.any fun r => Nat.blt (cnt r.1 l) r.2) ||
  T.any fun t => leq t.1 l && (match CS[t.2.1]? with
    | some c => carries K c.G l t.2.2
    | none => false)

def run (chk : List ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, a, b, c, d, acc =>
      !(Nat.beq a 0 && Nat.beq b 0 && Nat.beq c 0 && Nat.beq d 0) || chk acc
  | k + 1, lo, a, b, c, d, acc => (List.range 16).all fun x =>
      Nat.blt x lo || Nat.blt a (bt x 0) || Nat.blt b (bt x 1) || Nat.blt c (bt x 2) ||
        Nat.blt d (bt x 3) ||
        run chk k x (a - bt x 0) (b - bt x 1) (c - bt x 2) (d - bt x 3) (acc ++ [x])

def rowsum (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => bt x j + rowsum j r

lemma run_sound (chk : List ℕ → Bool) : ∀ (l : List ℕ) (lo a b c d : ℕ) (acc : List ℕ),
    run chk l.length lo a b c d acc = true → (lo :: l).Pairwise (· ≤ ·) → (∀ x ∈ l, x < 16) →
    rowsum 0 l = a → rowsum 1 l = b → rowsum 2 l = c → rowsum 3 l = d → chk (acc ++ l) = true
  | [], lo, a, b, c, d, acc, h, _, _, ha, hb, hc, hd => by
      simp only [rowsum] at ha hb hc hd
      subst ha hb hc hd
      simpa [run] using h
  | x :: l, lo, a, b, c, d, acc, h, hs, hl, ha, hb, hc, hd => by
      simp only [rowsum] at ha hb hc hd
      have h1 := List.all_eq_true.mp h x (List.mem_range.mpr (hl x (by simp)))
      have hlo : lo ≤ x := (List.pairwise_cons.mp hs).1 x (by simp)
      simp only [Bool.or_eq_true, Nat.blt_eq] at h1
      have h2 : run chk l.length x (a - bt x 0) (b - bt x 1) (c - bt x 2) (d - bt x 3)
          (acc ++ [x]) = true := by
        rcases h1 with ((((h | h) | h) | h) | h) | h
        all_goals first | exact h | (exfalso; omega)
      have := run_sound chk l x _ _ _ _ _ h2 (List.pairwise_cons.mp hs).2
        (fun y hy => hl y (by simp [hy])) (by omega) (by omega) (by omega) (by omega)
      simpa using this

lemma leq_eq : ∀ l s : List ℕ, leq l s = true → l = s
  | [], [], _ => rfl
  | a :: r, b :: s, h => by
      simp only [leq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leq_eq r s h.2]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h

lemma cnt_ofFn (q : ℕ) : ∀ (K : ℕ) (f : Fin K → ℕ),
    cnt q (List.ofFn f) = (univ.filter (fun i => f i &&& q ≠ 0)).card
  | 0, f => by simp [cnt]
  | K + 1, f => by
      rw [List.ofFn_succ, cnt, cnt_ofFn q K, card_filter, card_filter, Fin.sum_univ_succ]
      congr 1
      by_cases h : f 0 &&& q = 0
      · simp [h]
      · have : Nat.beq (f 0 &&& q) 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        simp [h, this]

lemma rowsum_ofFn (j : ℕ) : ∀ (K : ℕ) (f : Fin K → ℕ),
    rowsum j (List.ofFn f) = (univ.filter (fun i => (f i).testBit j = true)).card
  | 0, f => by simp [rowsum]
  | K + 1, f => by
      rw [List.ofFn_succ, rowsum, rowsum_ofFn j K, card_filter, card_filter, Fin.sum_univ_succ]
      congr 1
      cases h : (f 0).testBit j <;> simp [bt, h]

section Four
variable {m : ℕ} (A B C D : Finset (Fin m))

def col (x : Fin m) : ℕ :=
  (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 4 else 0) +
    (if x ∈ D then 8 else 0)

lemma col_lt (x : Fin m) : col A B C D x < 16 := by
  unfold col; split_ifs <;> omega

/-- The points lying in one of the sets selected by the mask `q`. -/
def sel (q : ℕ) : Finset (Fin m) := univ.filter (fun x => col A B C D x &&& q ≠ 0)

def row (j : ℕ) : Finset (Fin m) := univ.filter (fun x => (col A B C D x).testBit j = true)

lemma mem_row (j : ℕ) (x : Fin m) : x ∈ row A B C D j ↔ (col A B C D x).testBit j = true := by
  simp [row]

lemma row0 : row A B C D 0 = A := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row1 : row A B C D 1 = B := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row2 : row A B C D 2 = C := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row3 : row A B C D 3 = D := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma four {K a b c d : ℕ} (F : Finset (Finset (Fin m))) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hD : D ∈ F)
    (cA : A.card = a) (cB : B.card = b) (cC : C.card = c) (cD : D.card = d)
    (hU : (A ∪ B ∪ C ∪ D).card = K) (T : List (List ℕ × ℕ × List ℕ)) (CS : List Conf)
    (req : List (ℕ × ℕ)) (hreq : ∀ r ∈ req, r.2 ≤ (sel A B C D r.1).card)
    (hCS : ∀ t ∈ CS, t.ok K = true) (hrun : run (test K T CS req) K 0 a b c d [] = true) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨e₀, he₀⟩ : ∃ e : Fin K ↪ Fin m, univ.map e = A ∪ B ∪ C ∪ D := by
    let h : Fin K ≃ (A ∪ B ∪ C ∪ D : Finset (Fin m)) := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe, hU])
    refine ⟨h.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    ext v
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (h i).2
    · intro hv; exact ⟨h.symm ⟨v, hv⟩, congrArg Subtype.val (h.apply_symm_apply _)⟩
  let σ := Tuple.sort (fun i => col A B C D (e₀ i))
  let e : Fin K ↪ Fin m := σ.toEmbedding.trans e₀
  have he : univ.map e = A ∪ B ∪ C ∪ D := by
    rw [← he₀]; ext v
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp [e]⟩
  let f : Fin K → ℕ := fun i => col A B C D (e i)
  have mono : Monotone f := Tuple.monotone_sort (fun i => col A B C D (e₀ i))
  have hit (x : Fin m) (hx : col A B C D x ≠ 0) : ∃ i, e i = x := by
    have : x ∈ univ.map e := by
      rw [he]
      by_contra h
      simp only [mem_union, not_or] at h
      exact hx (by simp [col, h])
    simpa using this
  have cardq (P : ℕ → Prop) [DecidablePred P] (h0 : ¬ P 0) :
      (univ.filter (fun i => P (f i))).card = (univ.filter (fun x => P (col A B C D x))).card := by
    rw [← card_map e]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hit x (fun h => h0 (h ▸ hx))
      exact ⟨i, hx, rfl⟩
  have rs (j : ℕ) : rowsum j (List.ofFn f) = (row A B C D j).card := by
    rw [rowsum_ofFn, row]
    exact cardq (fun y => y.testBit j = true) (by simp)
  have key := run_sound (test K T CS req) (List.ofFn f) 0 a b c d [] (by simpa using hrun)
    (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, List.pairwise_ofFn.mpr
      (fun i j hij => mono hij.le)⟩)
    (by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact col_lt A B C D _)
    (by rw [rs, row0, cA]) (by rw [rs, row1, cB]) (by rw [rs, row2, cC]) (by rw [rs, row3, cD])
  simp only [List.nil_append, test, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at key
  rcases key with ⟨r, hr, hlt⟩ | ⟨t, _, _, h2⟩
  · exfalso
    have h1 := hreq r hr
    have h3 : cnt r.1 (List.ofFn f) = (sel A B C D r.1).card := by
      rw [cnt_ofFn, sel]
      exact cardq (fun y => y &&& r.1 ≠ 0) (by simp)
    rw [Nat.blt_eq] at hlt
    omega
  · cases hq : CS[t.2.1]? with
    | none => simp [hq] at h2
    | some cf =>
      simp only [hq, carries, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at h2
      obtain ⟨⟨s1, s2⟩, s3⟩ := h2
      let τ : Fin K → Fin K := fun i => ⟨t.2.2.getD i 0, s1 i i.2⟩
      have sur : Function.Surjective τ := by
        intro y
        obtain ⟨i, hi, h⟩ := s2 y y.2
        exact ⟨⟨i, hi⟩, Fin.ext h⟩
      have inj : Function.Injective τ := Finite.injective_iff_surjective.mpr sur
      apply Conf.sound cf (hCS cf (List.mem_of_getElem? hq)) F ((⟨τ, inj⟩ : Fin K ↪ Fin K).trans e) huc
      intro g hg
      obtain ⟨j, hj, hall⟩ := s3 g hg
      have hrow : (dec K g).map ((⟨τ, inj⟩ : Fin K ↪ Fin K).trans e) = row A B C D j := by
        ext x
        simp only [mem_map, mem_dec, mem_row]
        have gt (i : Fin K) : g.testBit i = (col A B C D (e (τ i))).testBit j := by
          rw [hall i i.2]
          congr 1
          rw [List.getD_eq_getElem _ _ (by simpa using s1 i i.2)]
          simp [f, τ]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [gt] at hi
          exact hi
        · intro hx
          obtain ⟨y, rfl⟩ := hit x (fun h => by rw [h] at hx; simp at hx)
          obtain ⟨i, rfl⟩ := sur y
          exact ⟨i, by rw [gt]; exact hx, rfl⟩
      rw [hrow]
      interval_cases j
      · rw [row0]; exact hA
      · rw [row1]; exact hB
      · rw [row2]; exact hC
      · rw [row3]; exact hD

/-- Lower bounds for the selected unions from the unions themselves. -/
lemma sel_union (q : ℕ) (X : Finset (Fin m)) (h : ∀ x ∈ X, col A B C D x &&& q ≠ 0) {n : ℕ}
    (hn : n ≤ X.card) : n ≤ (sel A B C D q).card :=
  hn.trans (card_le_card fun x hx => by simpa [sel] using h x hx)

end Four
/-- Lower bound for the union selected by a mask. -/
lemma sel_ge {m : ℕ} (A B C D : Finset (Fin m)) (q n : ℕ)
    (h : n ≤ ((if q.testBit 0 then A else ∅) ∪ (if q.testBit 1 then B else ∅) ∪
      (if q.testBit 2 then C else ∅) ∪ (if q.testBit 3 then D else ∅)).card) (hq : q < 16) :
    n ≤ (sel A B C D q).card := by
  refine h.trans (card_le_card fun x hx => ?_)
  simp only [sel, mem_filter, mem_univ, true_and]
  have fact : ∀ q < 16, ∀ a b c d : Bool,
      ((q.testBit 0 && a) || (q.testBit 1 && b) || (q.testBit 2 && c) || (q.testBit 3 && d)) = true →
      ((bif a then 1 else 0) + (bif b then 2 else 0) + (bif c then 4 else 0) +
        (bif d then 8 else 0)) &&& q ≠ 0 := by decide +kernel
  have h1 := fact q hq (decide (x ∈ A)) (decide (x ∈ B)) (decide (x ∈ C)) (decide (x ∈ D)) (by
    simp only [mem_union] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx with ((hx | hx) | hx) | hx <;> split_ifs at hx with h' <;> simp_all)
  simpa [col, Bool.cond_decide] using h1

def conf0 : Conf where
  G := [7,11,49,81]
  ws := [2,1,1,1,1,1,1]
  al := 1
  be := 4
  c :=
  (.split 4 (.split 0 (.split 7 (.split 8 (.leaf 2 [(1,9,20)] [(4,1,7), (6,2,7), (2,3,7), (2,5,7),
    (4,6,7), (4,10,7), (2,17,7), (3,24,7), (2,32,7), (4,48,7), (2,50,7), (2,64,7), (4,72,7),
    (4,80,7), (2,88,7), (2,96,7), (2,100,7), (2,104,7), (2,112,7), (2,113,7), (4,115,7),
    (2,123,7), (2,16,11), (1,20,11), (4,32,11), (2,33,11), (2,36,11), (2,38,11), (4,49,11),
    (2,52,11), (4,55,11), (2,64,11), (2,82,11), (2,85,11), (2,96,11), (2,98,11), (4,119,11),
    (4,12,49), (2,15,49), (4,16,49), (2,18,49), (2,22,49), (2,36,49), (2,56,49), (2,64,49),
    (2,65,49), (4,66,49), (2,68,49), (2,70,49), (2,74,49), (2,84,49), (1,9,81), (2,14,81),
    (2,18,81), (2,20,81), (1,24,81), (2,26,81), (2,28,81), (4,34,81), (4,40,81), (2,42,81),
    (4,43,81), (2,44,81), (2,63,81), (2,68,81), (2,76,81)]) (.leaf 1 [(2,15,32), (1,10,52),
    (2,20,57), (1,40,65), (1,33,66), (1,42,66), (1,56,70), (1,9,76), (1,40,79), (1,14,80),
    (1,8,85), (1,38,88), (4,57,95), (1,10,112), (3,11,121), (1,28,121)] [(2,1,7), (3,2,7),
    (1,3,7), (1,5,7), (2,6,7), (13,8,7), (3,16,7), (1,17,7), (1,18,7), (2,24,7), (1,32,7),
    (2,48,7), (1,64,7), (2,72,7), (1,74,7), (1,96,7), (1,98,7), (1,104,7), (3,8,11), (1,26,11),
    (1,34,11), (2,57,11), (1,64,11), (2,89,11), (1,96,11), (1,100,11), (1,106,11), (9,8,49),
    (3,15,49), (1,36,49), (1,50,49), (1,66,49), (1,80,49), (1,82,49), (1,84,49), (3,87,49),
    (6,89,49), (1,93,49), (9,8,81), (2,12,81), (7,15,81), (1,18,81), (1,22,81), (4,23,81),
    (1,34,81), (1,36,81), (1,44,81), (2,68,81)])) (.leaf 2 [(4,15,16), (2,9,20), (2,15,32),
    (2,5,40), (2,14,50), (4,15,64), (1,39,64), (1,34,65), (1,33,66), (1,40,66), (2,43,66),
    (2,56,70), (1,33,72), (2,38,72), (2,42,80), (2,48,80), (2,6,88), (2,52,89), (8,55,95),
    (2,6,112), (2,22,112), (1,24,117), (1,72,117), (2,10,118)] [(2,16,7), (3,34,7), (1,64,7),
    (1,65,7), (4,96,7), (2,104,7), (1,106,7), (2,1,11), (32,7,11), (2,26,11), (4,32,11),
    (2,36,11), (2,48,11), (2,74,11), (2,81,11), (2,98,11), (2,100,11), (1,103,11), (6,115,11),
    (12,7,49), (2,8,49), (2,11,49), (6,15,49), (4,18,49), (2,20,49), (3,24,49), (2,28,49),
    (2,44,49), (4,68,49), (2,76,49), (2,81,49), (2,82,49), (6,83,49), (6,87,49), (2,1,81),
    (6,2,81), (2,3,81), (10,7,81), (4,8,81), (2,10,81), (4,12,81), (14,15,81), (2,17,81),
    (2,36,81), (1,40,81), (2,51,81), (3,57,81), (2,84,81)])) (.split 8 (.leaf 2 [(2,9,16),
    (4,15,18), (2,17,20), (2,20,25), (3,15,32), (1,1,34), (3,15,34), (2,26,38), (1,21,40),
    (4,10,48), (6,11,55), (2,1,56), (4,15,64), (1,33,65), (1,33,66), (1,35,66), (2,43,66),
    (1,42,68), (1,40,70), (2,22,72), (2,47,74), (4,58,80), (2,50,82), (2,40,84), (6,11,87),
    (6,49,87), (1,15,97), (1,1,104), (2,14,112), (4,2,113), (6,11,113), (8,15,113), (1,21,113),
    (2,24,113), (2,28,113), (2,6,114), (2,24,117), (2,6,122)] [(51,0,7), (2,16,7), (2,36,7),
    (1,65,7), (1,70,7), (4,96,7), (1,104,7), (18,0,11), (25,7,11), (2,16,11), (3,32,11),
    (1,42,11), (4,49,11), (2,64,11), (4,81,11), (2,98,11), (2,100,11), (10,0,49), (2,3,49),
    (10,7,49), (2,36,49), (2,44,49), (3,68,49), (2,72,49), (2,76,49), (25,81,49), (29,0,81),
    (2,2,81), (2,5,81), (16,7,81), (4,12,81), (2,52,81), (2,88,81)]) (.leaf 2 [(1,6,10),
    (4,15,16), (2,12,17), (1,6,26), (4,15,32), (2,1,42), (2,9,44), (2,6,48), (1,26,48), (1,30,50),
    (6,11,55), (4,20,57), (1,22,58), (4,15,64), (2,34,65), (4,47,66), (1,24,68), (3,57,68),
    (1,10,70), (1,50,70), (1,3,72), (2,33,72), (1,38,72), (1,1,74), (1,43,74), (1,1,76),
    (1,34,78), (1,8,80), (1,14,80), (1,38,80), (2,8,81), (2,56,82), (6,11,87), (6,49,87),
    (1,22,88), (2,54,88), (1,48,92), (1,24,100), (2,14,112), (3,2,113), (1,3,113), (4,8,113),
    (6,11,113), (8,15,113), (2,8,117)] [(48,0,7), (2,16,7), (2,32,7), (4,40,7), (2,64,7),
    (1,96,7), (2,98,7), (1,100,7), (2,104,7), (18,0,11), (22,7,11), (2,18,11), (1,34,11),
    (4,49,11), (4,81,11), (3,96,11), (10,0,49), (2,5,49), (10,7,49), (10,8,49), (2,18,49),
    (1,76,49), (24,81,49), (30,0,81), (2,2,81), (16,7,81), (2,12,81), (2,28,81), (4,36,81),
    (2,52,81), (2,84,81)]))) (.split 74 (.leaf 2 [(2,1,28), (1,4,32), (1,15,33), (1,26,38),
    (2,4,42), (2,1,44), (3,4,48), (1,26,52), (4,8,53), (1,10,64), (2,15,64), (1,38,64), (2,34,65),
    (2,15,66), (2,32,66), (1,32,68), (1,33,68), (2,47,70), (4,2,72), (2,5,76), (1,10,80),
    (2,14,80), (2,46,82), (2,50,84), (6,53,87), (2,52,88), (1,52,90), (2,6,104), (2,10,112),
    (2,8,117), (8,15,117), (4,24,117)] [(14,4,7), (2,20,7), (2,32,7), (2,68,7), (4,96,7),
    (15,4,11), (5,16,11), (2,20,11), (2,22,11), (2,34,11), (5,36,11), (1,48,11), (9,49,11),
    (6,53,11), (2,64,11), (1,81,11), (6,85,11), (4,98,11), (3,100,11), (1,102,11), (8,0,49),
    (2,2,49), (2,3,49), (18,4,49), (4,7,49), (1,16,49), (2,40,49), (1,80,49), (1,81,49),
    (2,83,49), (18,85,49), (26,4,81), (10,7,81), (2,9,81), (4,12,81), (2,17,81), (4,18,81),
    (3,27,81), (2,40,81), (2,51,81), (2,56,81), (6,59,81)]) (.leaf 1 [(1,14,18), (1,17,28),
    (1,15,32), (1,4,33), (1,3,34), (1,1,44), (1,30,50), (2,8,53), (1,9,64), (1,37,64), (1,40,64),
    (1,40,65), (1,35,66), (1,26,68), (1,42,70), (1,16,72), (1,53,72), (1,4,73), (2,48,74),
    (1,52,74), (1,32,75), (1,36,75), (1,38,75), (1,56,84), (1,24,85), (3,53,87), (1,1,104),
    (1,5,104), (1,4,105), (1,6,112), (1,12,117), (4,15,117), (1,4,122)] [(7,4,7), (1,16,7),
    (1,34,7), (1,68,7), (2,74,7), (2,96,7), (6,4,11), (1,16,11), (2,20,11), (1,32,11), (1,36,11),
    (3,53,11), (4,74,11), (3,85,11), (1,98,11), (1,100,11), (10,4,49), (2,7,49), (1,8,49),
    (2,10,49), (1,18,49), (1,66,49), (3,74,49), (1,76,49), (1,80,49), (1,82,49), (7,85,49),
    (2,88,49), (1,2,81), (12,4,81), (5,7,81), (1,12,81), (1,24,81), (2,74,81)])))

lemma conf0_ok : conf0.ok 7 = true := by decide +kernel

def conf1 : Conf where
  G := [7,11,49,82]
  ws := [3,3,1,1,2,1,1]
  al := 1
  be := 6
  c :=
  (.split 0 (.split 7 (.leaf 1 [] [(3,1,7), (3,2,7), (5,4,7), (2,5,7), (2,6,7), (2,8,7), (3,16,7),
    (3,24,7), (2,28,7), (2,32,7), (1,37,7), (2,40,7), (2,48,7), (2,53,7), (1,56,7), (1,60,7),
    (3,64,7), (2,76,7), (3,80,7), (1,90,7), (3,96,7), (3,104,7), (1,108,7), (2,112,7), (1,8,11),
    (1,16,11), (1,17,11), (1,18,11), (3,32,11), (1,38,11), (1,42,11), (1,53,11), (4,68,11),
    (1,69,11), (2,72,11), (2,88,11), (1,96,11), (1,97,11), (1,98,11), (1,113,11), (5,118,11),
    (1,120,11), (2,10,49), (2,12,49), (1,14,49), (3,20,49), (1,31,49), (2,34,49), (2,43,49),
    (2,52,49), (1,56,49), (2,64,49), (2,66,49), (1,70,49), (2,72,49), (1,74,49), (1,76,49),
    (1,79,49), (1,84,49), (1,91,49), (1,92,49), (1,108,49), (1,116,49), (2,8,82), (2,9,82),
    (2,12,82), (1,13,82), (2,33,82), (4,36,82), (1,39,82), (2,40,82), (1,41,82), (3,44,82),
    (1,48,82), (1,53,82), (2,65,82), (1,71,82), (1,73,82), (3,79,82), (1,84,82), (3,100,82)])
    (.leaf 2 [(2,14,16), (2,2,17), (2,1,18), (2,13,28), (2,33,34), (2,6,40), (1,5,41), (2,6,52),
    (2,46,52), (2,10,56), (2,38,60), (2,1,66), (1,41,68), (1,45,69), (2,40,70), (3,32,75),
    (2,5,80), (1,5,84), (1,69,84), (2,73,84), (2,8,85), (2,9,88), (12,55,95), (2,66,97),
    (2,33,98)] [(6,20,7), (6,24,7), (2,28,7), (4,32,7), (4,68,7), (6,76,7), (6,96,7), (3,104,7),
    (36,7,11), (8,8,11), (6,16,11), (3,32,11), (6,36,11), (2,40,11), (3,48,11), (5,64,11),
    (2,72,11), (4,80,11), (2,90,11), (5,100,11), (3,104,11), (2,112,11), (2,120,11), (4,2,49),
    (20,7,49), (2,10,49), (6,11,49), (4,12,49), (10,15,49), (2,34,49), (2,37,49), (2,40,49),
    (1,43,49), (3,48,49), (3,68,49), (2,72,49), (2,74,49), (5,82,49), (10,87,49), (2,88,49),
    (2,92,49), (4,108,49), (2,112,49), (1,116,49), (2,1,82), (2,4,82), (18,7,82), (2,9,82),
    (4,12,82), (22,15,82), (2,36,82), (2,42,82), (6,44,82), (3,49,82), (2,56,82), (4,59,82),
    (5,64,82), (4,65,82), (4,72,82), (2,96,82), (1,100,82), (1,116,82)])) (.leaf 2 [(2,2,17),
    (2,1,18), (1,10,20), (2,14,20), (1,10,24), (2,9,28), (6,15,32), (2,2,33), (2,4,42), (2,2,48),
    (2,10,48), (2,38,48), (2,5,52), (2,9,52), (10,11,55), (4,6,56), (2,60,64), (2,33,66),
    (2,65,66), (2,41,68), (2,46,72), (2,5,80), (2,13,80), (2,73,80), (10,11,87), (10,49,87),
    (2,69,92), (2,97,98), (10,11,115), (12,15,115), (2,70,120)] [(70,0,7), (3,16,7), (3,20,7),
    (5,24,7), (2,28,7), (1,30,7), (4,32,7), (4,64,7), (6,72,7), (2,96,7), (4,100,7), (6,104,7),
    (32,0,11), (22,7,11), (5,16,11), (1,26,11), (4,40,11), (8,49,11), (2,64,11), (2,74,11),
    (8,82,11), (6,96,11), (2,100,11), (18,0,49), (18,7,49), (2,8,49), (2,12,49), (4,34,49),
    (2,50,49), (2,64,49), (4,68,49), (6,76,49), (30,82,49), (4,88,49), (38,0,82), (4,1,82),
    (2,4,82), (28,7,82), (2,8,82), (4,12,82), (4,36,82), (4,40,82), (2,65,82), (4,108,82),
    (2,112,82)]))

lemma conf1_ok : conf1.ok 7 = true := by decide +kernel

def conf2 : Conf where
  G := [7,11,49,84]
  ws := [2,1,2,0,2,1,1]
  al := 2
  be := 9
  c :=
  (.split 0 (.split 2 (.split 1 (.split 8 (.split 10 (.leaf 1 [] [(1,4,7), (1,13,7), (5,16,7),
    (3,24,7), (1,25,7), (1,28,7), (3,32,7), (3,44,7), (3,48,7), (1,53,7), (3,56,7), (1,58,7),
    (7,64,7), (1,68,7), (3,76,7), (3,80,7), (1,90,7), (2,96,7), (1,97,7), (2,98,7), (5,104,7),
    (1,112,7), (4,121,7), (3,124,7), (2,24,11), (1,26,11), (3,88,11), (1,106,11), (1,120,11),
    (4,4,49), (3,6,49), (1,9,49), (5,12,49), (3,14,49), (1,32,49), (3,34,49), (3,36,49),
    (3,42,49), (5,66,49), (2,68,49), (1,70,49), (5,71,49), (6,72,49), (4,74,49), (1,78,49),
    (1,86,49), (2,93,49), (3,96,49), (1,100,49), (1,105,49), (1,108,49), (1,124,49), (3,3,84),
    (1,5,84), (4,9,84), (3,11,84), (1,17,84), (3,18,84), (1,20,84), (2,26,84), (2,27,84),
    (3,32,84), (3,33,84), (2,34,84), (1,35,84), (1,38,84), (7,40,84), (3,41,84), (2,42,84),
    (1,43,84), (1,46,84), (1,50,84), (1,53,84), (3,65,84), (1,67,84), (1,72,84), (3,73,84),
    (1,74,84), (1,75,84), (1,82,84), (1,98,84), (2,106,84)]) (.leaf 1 [(1,13,24), (1,14,26),
    (1,9,28), (1,12,41), (2,10,56), (1,44,56), (1,46,56), (2,14,58), (1,25,72), (1,44,73),
    (2,41,76), (1,73,76), (1,40,94), (1,10,108), (1,10,120)] [(1,3,7), (15,10,7), (5,16,7),
    (4,24,7), (1,26,7), (3,36,7), (2,42,7), (1,43,7), (3,48,7), (3,49,7), (1,50,7), (2,64,7),
    (1,67,7), (2,74,7), (1,78,7), (3,80,7), (1,82,7), (3,86,7), (4,96,7), (1,100,7), (1,104,7),
    (1,105,7), (3,106,7), (4,113,7), (1,26,11), (3,88,11), (1,104,11), (5,4,49), (3,10,49),
    (4,12,49), (7,15,49), (4,32,49), (3,34,49), (1,38,49), (1,40,49), (1,44,49), (5,64,49),
    (5,66,49), (3,68,49), (1,70,49), (3,74,49), (1,75,49), (2,87,49), (1,90,49), (5,92,49),
    (9,94,49), (1,96,49), (3,104,49), (1,112,49), (2,124,49), (2,3,84), (1,5,84), (3,6,84),
    (4,9,84), (13,10,84), (7,15,84), (1,17,84), (3,18,84), (1,20,84), (3,32,84), (3,33,84),
    (2,34,84), (1,35,84), (5,40,84), (3,42,84), (1,55,84), (3,65,84), (6,72,84), (1,73,84),
    (1,97,84), (3,98,84)])) (.leaf 1 [(1,13,24), (1,14,24), (1,12,25), (1,9,28), (1,41,44),
    (1,12,56), (1,14,56), (1,46,56), (1,14,58), (2,41,76), (1,73,76), (1,40,78), (1,73,88),
    (9,57,95), (1,105,108), (1,10,120), (1,43,121)] [(1,6,7), (24,8,7), (5,16,7), (1,20,7),
    (2,24,7), (3,26,7), (3,32,7), (1,40,7), (2,42,7), (3,48,7), (1,50,7), (3,53,7), (3,64,7),
    (2,72,7), (1,74,7), (3,80,7), (1,82,7), (5,96,7), (5,104,7), (1,112,7), (3,115,7), (1,117,7),
    (1,24,11), (3,57,11), (2,88,11), (1,90,11), (1,106,11), (5,4,49), (13,8,49), (3,12,49),
    (7,15,49), (3,18,49), (1,23,49), (1,32,49), (3,36,49), (1,38,49), (2,44,49), (3,64,49),
    (4,66,49), (1,67,49), (3,68,49), (1,70,49), (4,72,49), (4,74,49), (7,92,49), (3,98,49),
    (1,100,49), (3,3,84), (1,5,84), (2,6,84), (8,8,84), (4,9,84), (3,10,84), (16,15,84),
    (1,17,84), (3,32,84), (3,33,84), (5,34,84), (1,35,84), (3,40,84), (3,42,84), (2,55,84),
    (1,64,84), (3,65,84), (1,66,84), (1,73,84), (1,97,84), (2,106,84)])) (.leaf 1 [(1,5,17),
    (1,1,18), (1,4,18), (1,1,20), (1,13,24), (1,12,25), (1,14,26), (1,1,28), (1,1,36), (1,1,44),
    (1,4,48), (2,6,48), (1,6,50), (7,11,55), (2,14,56), (1,44,56), (1,46,58), (3,15,64),
    (1,18,64), (1,38,64), (1,33,66), (1,1,68), (2,33,68), (3,10,72), (1,43,73), (1,1,76),
    (1,40,78), (1,1,80), (1,3,80), (1,67,80), (1,1,82), (1,32,82), (2,40,85), (9,49,87), (1,1,88),
    (1,1,100), (2,76,104), (1,85,104), (3,1,108), (4,8,117), (9,15,117), (1,10,120)] [(44,1,7),
    (5,16,7), (4,24,7), (1,26,7), (3,32,7), (3,41,7), (3,65,7), (5,96,7), (2,104,7), (3,106,7),
    (4,1,11), (13,7,11), (1,26,11), (3,49,11), (7,85,11), (2,88,11), (1,90,11), (13,1,49),
    (2,3,49), (3,4,49), (14,7,49), (4,12,49), (1,35,49), (2,36,49), (1,40,49), (1,44,49),
    (1,64,49), (2,66,49), (2,73,49), (5,74,49), (20,85,49), (1,97,49), (3,98,49), (1,105,49),
    (1,112,49), (35,1,84), (16,7,84), (1,8,84), (5,9,84), (3,32,84), (5,34,84), (3,40,84),
    (5,42,84), (1,64,84), (2,66,84), (1,70,84), (3,74,84)])) (.leaf 2 [(2,5,16), (1,2,17),
    (1,4,17), (1,3,18), (2,2,20), (2,13,24), (2,14,24), (2,12,25), (2,9,28), (2,4,33), (2,41,44),
    (4,6,48), (2,36,48), (2,6,50), (14,11,55), (2,12,56), (4,14,56), (2,46,58), (1,36,65),
    (1,38,66), (1,18,67), (4,33,68), (2,65,68), (2,41,72), (2,43,75), (2,9,76), (2,41,76),
    (2,40,78), (3,3,80), (2,65,80), (2,3,82), (2,9,88), (2,2,97), (1,2,100), (1,65,100),
    (2,76,105), (2,105,108), (2,2,112), (18,15,119), (2,2,120)] [(64,2,7), (6,16,7), (4,18,7),
    (6,24,7), (4,26,7), (4,34,7), (2,35,7), (6,40,7), (4,64,7), (2,70,7), (6,72,7), (7,96,7),
    (3,98,7), (4,104,7), (6,106,7), (8,2,11), (20,7,11), (2,26,11), (6,51,11), (14,86,11),
    (4,88,11), (2,90,11), (12,2,49), (7,4,49), (28,7,49), (2,8,49), (6,12,49), (2,16,49),
    (3,36,49), (4,44,49), (9,64,49), (9,66,49), (1,67,49), (6,72,49), (10,74,49), (36,86,49),
    (14,92,49), (11,116,49), (10,1,84), (56,2,84), (14,7,84), (16,8,84), (4,9,84), (6,10,84),
    (14,32,84), (6,34,84), (1,38,84), (6,40,84), (10,42,84), (1,64,84), (6,73,84), (1,80,84),
    (3,96,84), (3,98,84), (3,113,84)])) (.leaf 1 [(1,3,16), (1,5,16), (1,4,17), (1,6,18),
    (1,1,20), (1,13,24), (1,12,25), (1,14,26), (1,9,28), (1,4,33), (1,41,44), (1,4,48), (2,6,48),
    (1,38,50), (7,11,55), (2,14,56), (1,44,56), (1,46,58), (1,35,64), (2,41,64), (2,33,68),
    (1,65,68), (1,32,70), (4,59,72), (1,73,76), (2,3,80), (1,65,80), (1,67,82), (9,49,87),
    (2,10,88), (1,73,88), (1,75,90), (1,97,100), (2,76,105), (1,78,106), (1,105,108), (1,66,112),
    (7,8,117), (9,15,117), (1,2,120)] [(41,0,7), (3,16,7), (2,18,7), (4,24,7), (1,26,7), (3,32,7),
    (3,40,7), (1,64,7), (2,66,7), (3,74,7), (5,96,7), (5,104,7), (4,0,11), (10,7,11), (1,26,11),
    (7,49,11), (7,84,11), (2,90,11), (1,106,11), (17,0,49), (3,2,49), (2,4,49), (14,7,49),
    (1,8,49), (4,12,49), (3,36,49), (1,44,49), (3,64,49), (2,66,49), (3,72,49), (1,74,49),
    (23,84,49), (3,98,49), (31,0,84), (4,1,84), (3,2,84), (16,7,84), (1,8,84), (4,9,84),
    (3,10,84), (3,32,84), (5,34,84), (3,40,84), (5,42,84), (1,65,84), (1,73,84)]))

lemma conf2_ok : conf2.ok 7 = true := by decide +kernel

def conf3 : Conf where
  G := [7,11,49,112]
  ws := [4,3,2,1,3,3,2]
  al := 1
  be := 9
  c :=
  (.split 0 (.split 4 (.split 7 (.split 8 (.leaf 2 [(1,24,65)] [(10,1,7), (12,2,7), (4,3,7),
    (6,5,7), (8,6,7), (1,10,7), (1,12,7), (8,16,7), (4,17,7), (2,26,7), (6,32,7), (8,40,7),
    (6,44,7), (6,48,7), (8,49,7), (4,53,7), (4,56,7), (5,57,7), (5,61,7), (11,64,7), (2,68,7),
    (6,72,7), (8,80,7), (2,82,7), (6,88,7), (2,92,7), (6,96,7), (4,100,7), (6,104,7), (2,108,7),
    (2,112,7), (5,122,7), (8,9,11), (4,16,11), (6,20,11), (2,40,11), (2,41,11), (2,64,11),
    (4,84,11), (2,96,11), (7,119,11), (4,121,11), (6,10,49), (11,12,49), (6,18,49), (6,23,49),
    (9,24,49), (6,28,49), (6,32,49), (4,33,49), (4,34,49), (8,36,49), (4,42,49), (2,52,49),
    (1,64,49), (5,65,49), (8,66,49), (8,68,49), (2,69,49), (9,71,49), (6,72,49), (4,73,49),
    (4,76,49), (3,10,112), (10,11,112), (4,13,112), (6,14,112), (2,20,112), (2,22,112),
    (2,25,112), (2,26,112), (2,34,112), (2,38,112), (6,47,112), (2,51,112), (12,55,112),
    (4,61,112), (4,70,112), (6,74,112), (4,76,112), (2,78,112), (2,98,112)]) (.leaf 1 [(1,15,17),
    (1,9,28), (3,15,32), (1,9,44), (1,26,44), (2,10,56), (2,20,57), (1,36,58), (1,33,72),
    (1,40,72), (1,25,74), (2,40,74), (1,24,75), (1,33,76), (1,40,76), (2,42,76), (1,26,79),
    (2,9,108), (1,20,120), (1,22,120), (6,12,121)] [(5,1,7), (6,2,7), (2,3,7), (3,5,7), (4,6,7),
    (21,8,7), (3,16,7), (2,24,7), (1,28,7), (3,32,7), (1,44,7), (3,48,7), (2,49,7), (1,52,7),
    (2,64,7), (4,72,7), (4,80,7), (2,88,7), (1,92,7), (2,96,7), (1,98,7), (4,104,7), (1,112,7),
    (6,113,7), (1,117,7), (2,24,11), (1,40,11), (1,41,11), (5,57,11), (2,73,11), (1,82,11),
    (2,84,11), (1,88,11), (2,96,11), (2,100,11), (2,106,11), (7,120,11), (9,8,49), (2,13,49),
    (7,15,49), (3,16,49), (3,18,49), (1,34,49), (3,36,49), (5,64,49), (3,65,49), (4,66,49),
    (5,68,49), (1,69,49), (10,120,49), (19,8,112), (3,10,112), (3,14,112), (9,15,112), (1,17,112),
    (1,20,112), (1,28,112), (2,34,112), (1,38,112), (2,70,112), (1,78,112)])) (.leaf 2 [(8,15,16),
    (1,3,18), (1,17,18), (1,8,22), (2,9,28), (2,3,32), (3,20,34), (3,20,42), (2,9,44), (2,10,48),
    (1,38,48), (1,10,52), (1,26,52), (1,22,56), (3,17,64), (4,32,64), (2,41,64), (2,24,65),
    (4,36,65), (2,16,69), (2,16,70), (2,24,70), (2,27,72), (1,38,72), (2,28,73), (2,28,74),
    (2,40,74), (3,26,75), (2,25,76), (2,33,76), (1,12,122)] [(4,18,7), (2,20,7), (4,32,7),
    (2,36,7), (8,40,7), (4,64,7), (4,72,7), (2,73,7), (8,80,7), (2,82,7), (6,88,7), (2,92,7),
    (6,96,7), (2,100,7), (6,104,7), (2,106,7), (2,108,7), (42,7,11), (7,8,11), (6,24,11),
    (3,32,11), (1,42,11), (3,48,11), (3,56,11), (6,72,11), (3,81,11), (4,84,11), (6,96,11),
    (2,98,11), (2,100,11), (2,112,11), (5,113,11), (12,2,49), (6,5,49), (12,7,49), (8,8,49),
    (4,11,49), (11,12,49), (14,15,49), (2,33,49), (2,64,49), (6,66,49), (10,68,49), (2,74,49),
    (4,76,49), (10,1,112), (2,3,112), (8,6,112), (16,7,112), (4,9,112), (7,10,112), (5,11,112),
    (4,13,112), (6,14,112), (18,15,112), (1,30,112), (2,34,112), (2,36,112), (4,44,112),
    (4,51,112), (4,57,112), (4,61,112), (2,66,112), (2,78,112)])) (.leaf 6 [(20,15,16), (6,1,18),
    (5,4,25), (1,5,28), (6,1,34), (5,28,34), (6,5,40), (5,26,44), (2,10,48), (6,22,48), (6,2,52),
    (4,4,56), (4,6,56), (4,42,56), (4,42,60), (28,15,64), (6,38,64), (6,41,64), (12,20,65),
    (2,28,65), (1,24,66), (10,23,68), (1,28,68), (8,32,68), (6,24,69), (12,24,70), (12,40,72),
    (11,24,73), (1,44,73), (6,17,74), (12,44,74), (4,5,76), (3,17,76), (1,25,76), (12,33,76),
    (4,40,77), (6,28,79), (4,42,79), (7,5,92), (20,9,116), (4,18,116), (6,26,116)] [(84,4,7),
    (16,16,7), (12,20,7), (4,28,7), (18,32,7), (12,68,7), (12,80,7), (6,82,7), (18,88,7),
    (24,96,7), (6,98,7), (6,104,7), (6,108,7), (55,4,11), (40,8,11), (3,17,11), (8,18,11),
    (1,26,11), (4,32,11), (24,36,11), (8,40,11), (10,48,11), (42,53,11), (2,64,11), (4,65,11),
    (12,80,11), (12,84,11), (5,89,11), (1,90,11), (20,100,11), (24,104,11), (6,112,11),
    (54,116,11), (17,2,49), (60,4,49), (36,7,49), (8,8,49), (4,9,49), (10,10,49), (10,11,49),
    (24,12,49), (6,32,49), (7,34,49), (23,66,49), (24,72,49), (4,76,49), (1,114,49), (30,116,49),
    (18,1,112), (13,2,112), (12,3,112), (120,4,112), (20,6,112), (48,7,112), (18,10,112),
    (36,11,112), (12,12,112), (12,13,112), (18,14,112), (6,78,112)])) (.split 12 (.split 2 (.leaf
    5 [(32,4,8), (13,15,16), (5,5,24), (16,15,32), (5,1,34), (2,1,36), (9,20,42), (5,1,44),
    (10,6,48), (5,10,48), (3,10,52), (35,11,55), (8,1,56), (1,6,56), (2,22,56), (15,15,64),
    (1,17,64), (3,22,64), (5,25,64), (3,33,64), (3,39,64), (1,42,64), (8,36,65), (5,8,68),
    (5,10,68), (2,33,68), (4,24,70), (9,31,72), (5,33,72), (11,40,72), (10,26,73), (7,27,74),
    (5,41,74), (1,15,81), (5,1,84), (3,15,97), (1,1,106), (45,11,119)] [(203,0,7), (9,17,7),
    (6,20,7), (16,24,7), (14,32,7), (4,36,7), (4,40,7), (3,64,7), (7,65,7), (20,80,7), (5,84,7),
    (15,88,7), (5,92,7), (20,96,7), (2,98,7), (12,104,7), (5,108,7), (75,0,11), (53,7,11),
    (17,16,11), (10,40,11), (25,49,11), (5,72,11), (3,82,11), (10,100,11), (14,104,11),
    (35,112,11), (30,0,49), (5,3,49), (2,4,49), (3,5,49), (65,7,49), (2,8,49), (5,18,49),
    (15,28,49), (10,34,49), (6,36,49), (2,37,49), (5,44,49), (2,52,49), (20,66,49), (13,68,49),
    (5,69,49), (20,76,49), (2,82,49), (3,98,49), (15,112,49), (45,0,112), (5,3,112), (7,5,112),
    (9,6,112), (85,7,112), (20,9,112), (12,10,112), (10,13,112), (15,14,112), (10,18,112),
    (5,20,112), (5,38,112), (5,44,112), (6,70,112), (3,74,112), (5,76,112), (10,78,112)]) (.leaf 2
    [(14,4,8), (4,3,16), (2,15,16), (6,15,18), (2,1,20), (2,9,21), (1,1,22), (4,1,26), (2,2,33),
    (2,9,36), (1,1,42), (1,20,42), (2,5,48), (4,6,48), (2,10,52), (14,11,55), (2,1,56), (2,2,56),
    (2,19,64), (6,27,64), (2,38,64), (1,24,65), (5,32,65), (3,15,66), (4,17,66), (1,25,66),
    (2,42,68), (2,40,69), (2,16,72), (1,22,72), (2,24,72), (1,25,72), (1,39,72), (1,43,72),
    (4,32,73), (2,33,74), (1,36,74), (1,24,75), (2,2,84), (2,2,92), (2,2,97), (1,2,108),
    (7,2,112), (12,2,113), (2,28,113), (3,36,114), (18,11,119), (2,68,122)] [(73,0,7), (4,16,7),
    (1,20,7), (3,32,7), (4,34,7), (8,40,7), (4,64,7), (8,80,7), (2,82,7), (10,88,7), (8,96,7),
    (2,98,7), (6,104,7), (1,108,7), (30,0,11), (13,7,11), (6,24,11), (2,34,11), (2,41,11),
    (10,49,11), (3,70,11), (3,74,11), (2,84,11), (3,97,11), (4,100,11), (2,105,11), (14,112,11),
    (12,0,49), (8,2,49), (26,7,49), (2,8,49), (2,13,49), (4,20,49), (6,44,49), (6,68,49),
    (4,72,49), (8,76,49), (20,112,49), (39,0,112), (4,5,112), (4,6,112), (34,7,112), (4,9,112),
    (8,10,112), (2,13,112), (6,14,112), (4,28,112), (2,36,112), (1,70,112), (2,78,112)])) (.split
    2 (.split 10 (.leaf 2 [(3,1,24), (3,1,28), (1,9,28), (3,13,32), (1,5,36), (4,6,48), (2,42,48),
    (1,22,52), (1,42,52), (1,8,54), (14,11,55), (4,14,56), (2,9,64), (4,17,64), (1,28,64),
    (3,20,65), (3,36,65), (1,22,68), (1,33,68), (2,20,69), (1,28,70), (1,5,72), (4,36,72),
    (7,43,72), (3,32,73), (3,44,73), (1,24,75), (3,20,76), (5,25,76), (1,45,77), (2,16,79),
    (1,12,82), (1,13,85), (2,1,88), (2,12,98), (2,1,100), (2,8,101), (10,12,112), (10,4,113),
    (8,8,113), (12,12,113), (2,18,113), (6,34,113), (18,11,119), (4,26,124), (1,42,124),
    (1,70,124)] [(62,0,7), (6,16,7), (6,24,7), (2,29,7), (6,32,7), (4,40,7), (3,44,7), (4,64,7),
    (6,80,7), (4,84,7), (4,88,7), (6,92,7), (8,96,7), (2,100,7), (6,104,7), (6,108,7), (30,0,11),
    (2,7,11), (4,16,11), (3,33,11), (1,37,11), (6,40,11), (2,41,11), (10,49,11), (3,64,11),
    (8,68,11), (2,80,11), (4,81,11), (1,82,11), (1,105,11), (14,112,11), (12,0,49), (4,3,49),
    (2,4,49), (4,5,49), (26,7,49), (4,8,49), (8,12,49), (4,18,49), (4,66,49), (44,112,49),
    (66,0,112), (2,4,112), (4,6,112), (34,7,112), (2,14,112), (2,38,112), (4,66,112), (2,70,112),
    (6,74,112), (2,78,112)]) (.split 6 (.leaf 1 [(2,10,24), (2,13,26), (1,1,28), (1,15,32),
    (1,1,34), (1,9,36), (1,9,40), (2,1,42), (2,9,48), (1,14,48), (1,10,52), (7,11,55), (1,10,56),
    (1,14,56), (2,28,64), (3,24,65), (2,17,68), (1,25,68), (1,33,68), (1,39,68), (1,32,69),
    (1,33,72), (1,16,73), (1,36,73), (1,16,74), (2,36,74), (4,40,75), (1,10,76), (1,20,76),
    (2,41,76), (2,16,78), (1,4,82), (2,12,89), (7,12,112), (5,4,113), (4,8,113), (6,12,113),
    (1,18,113), (2,34,113), (9,11,119), (5,10,124)] [(32,0,7), (3,20,7), (2,26,7), (4,32,7),
    (3,44,7), (2,64,7), (3,72,7), (3,80,7), (2,84,7), (1,89,7), (1,90,7), (4,92,7), (4,96,7),
    (3,104,7), (1,108,7), (15,0,11), (2,7,11), (2,16,11), (5,49,11), (3,64,11), (2,72,11),
    (1,80,11), (3,88,11), (2,100,11), (7,112,11), (6,0,49), (2,3,49), (3,5,49), (13,7,49),
    (4,12,49), (2,18,49), (2,66,49), (1,98,49), (21,112,49), (34,0,112), (1,4,112), (17,7,112),
    (3,10,112), (1,22,112), (1,38,112), (2,66,112), (2,70,112)]) (.leaf 4 [(4,12,17), (1,5,32),
    (9,15,32), (4,1,34), (2,9,36), (2,5,40), (8,1,42), (4,6,48), (4,10,48), (4,14,48), (4,6,52),
    (28,11,55), (8,6,56), (4,16,64), (2,22,64), (10,36,64), (3,20,65), (9,28,65), (8,8,68),
    (7,33,68), (3,16,69), (1,37,69), (3,1,70), (2,22,70), (2,39,70), (1,41,70), (4,10,72),
    (4,17,72), (3,25,72), (1,33,72), (4,32,73), (4,36,73), (8,27,74), (3,41,74), (5,44,74),
    (8,26,75), (7,6,76), (2,24,76), (15,40,76), (5,16,78), (3,28,78), (3,40,78), (1,1,84),
    (1,5,84), (3,12,89), (4,6,96), (4,1,98), (8,13,108), (28,12,112), (12,4,113), (2,8,113),
    (24,12,113), (12,18,113), (36,11,119), (20,6,124)] [(133,0,7), (12,16,7), (3,24,7), (10,32,7),
    (4,38,7), (7,44,7), (5,68,7), (12,72,7), (20,80,7), (12,88,7), (6,92,7), (18,100,7),
    (12,104,7), (11,108,7), (60,0,11), (13,7,11), (13,20,11), (15,24,11), (1,25,11), (20,49,11),
    (12,64,11), (6,84,11), (12,96,11), (1,105,11), (28,112,11), (24,0,49), (8,3,49), (12,4,49),
    (52,7,49), (8,8,49), (16,12,49), (8,34,49), (4,82,49), (62,112,49), (8,114,49), (114,0,112),
    (4,4,112), (8,5,112), (16,6,112), (68,7,112), (14,9,112), (12,10,112), (16,66,112)]))) (.leaf
    2 [(2,2,4), (8,15,16), (2,2,17), (2,9,28), (6,15,32), (6,1,34), (2,10,38), (5,9,40), (2,1,44),
    (2,6,48), (4,14,48), (2,2,52), (14,11,55), (2,2,56), (2,12,56), (2,2,60), (4,3,64), (4,15,64),
    (2,33,64), (1,18,65), (3,20,65), (2,24,65), (1,17,66), (1,28,66), (4,35,66), (2,36,66),
    (4,18,67), (4,13,68), (1,17,68), (1,22,68), (2,25,68), (2,33,68), (2,36,69), (4,16,70),
    (2,1,72), (4,24,72), (2,40,72), (3,40,73), (3,44,73), (1,36,74), (5,41,74), (4,2,76),
    (2,24,76), (2,41,76), (3,28,77), (1,44,77), (1,18,78), (2,24,78), (3,36,78), (1,9,92),
    (2,2,97), (1,10,105), (14,2,112), (4,12,112), (12,2,113), (4,4,113), (8,8,113), (12,12,113),
    (10,12,114), (18,11,119)] [(80,0,7), (5,20,7), (1,22,7), (6,32,7), (2,46,7), (4,64,7),
    (2,72,7), (1,80,7), (2,82,7), (4,84,7), (3,86,7), (9,88,7), (3,92,7), (8,96,7), (2,98,7),
    (6,104,7), (2,108,7), (30,0,11), (20,7,11), (4,26,11), (4,42,11), (10,49,11), (2,72,11),
    (7,80,11), (1,88,11), (4,100,11), (2,104,11), (14,112,11), (12,0,49), (8,2,49), (6,4,49),
    (26,7,49), (4,8,49), (8,12,49), (42,112,49), (72,0,112), (2,4,112), (6,5,112), (8,6,112),
    (34,7,112), (6,10,112)]))))

lemma conf3_ok : conf3.ok 7 = true := by decide +kernel

def conf4 : Conf where
  G := [7,11,52,88]
  ws := [2,2,2,2,2,1,1]
  al := 1
  be := 6
  c :=
  (.split 0 (.split 1 (.split 7 (.leaf 1 [] [(4,2,7), (2,3,7), (4,4,7), (2,5,7), (2,6,7), (2,8,7),
    (2,16,7), (2,24,7), (2,27,7), (1,32,7), (3,40,7), (3,52,7), (2,60,7), (1,65,7), (2,72,7),
    (1,76,7), (3,80,7), (4,88,7), (2,98,7), (2,107,7), (1,112,7), (3,116,7), (1,121,7), (2,8,11),
    (2,16,11), (2,18,11), (1,32,11), (3,36,11), (3,48,11), (1,49,11), (2,52,11), (1,56,11),
    (3,64,11), (1,84,11), (1,89,11), (4,96,11), (2,100,11), (1,112,11), (2,9,52), (2,10,52),
    (1,11,52), (2,12,52), (1,17,52), (1,20,52), (3,32,52), (1,34,52), (1,41,52), (1,42,52),
    (1,44,52), (3,47,52), (2,65,52), (1,66,52), (3,68,52), (1,73,52), (1,74,52), (2,75,52),
    (1,82,52), (1,90,52), (2,104,52), (2,121,52), (1,122,52), (1,11,88), (1,17,88), (1,20,88),
    (3,33,88), (2,34,88), (1,35,88), (1,37,88), (1,38,88), (1,50,88), (2,59,88), (3,63,88),
    (2,64,88), (2,66,88), (1,67,88), (1,69,88), (1,70,88), (1,72,88), (1,81,88), (2,97,88)])
    (.leaf 1 [(2,15,16), (2,12,18), (2,15,32), (1,3,48), (1,8,50), (2,15,64), (3,55,64),
    (1,17,68), (1,55,68), (1,37,72), (1,4,73), (1,4,74), (1,34,76), (1,67,80), (1,4,82),
    (1,3,112), (1,35,112)] [(2,16,7), (1,36,7), (1,68,7), (1,72,7), (2,80,7), (1,84,7), (2,96,7),
    (2,104,7), (13,7,11), (2,20,11), (2,24,11), (3,32,11), (1,36,11), (2,48,11), (1,56,11),
    (1,72,11), (3,88,11), (2,96,11), (2,100,11), (2,120,11), (7,7,52), (1,8,52), (2,9,52),
    (2,10,52), (5,15,52), (1,34,52), (1,41,52), (1,42,52), (1,49,52), (2,66,52), (1,81,52),
    (2,89,52), (3,90,52), (6,95,52), (1,97,52), (2,121,52), (4,2,88), (1,4,88), (2,5,88),
    (2,6,88), (11,7,88), (2,8,88), (2,33,88), (1,36,88), (2,40,88), (2,43,88), (1,52,88),
    (3,65,88), (1,69,88), (1,70,88), (1,97,88), (2,98,88)])) (.leaf 1 [(2,15,16), (1,4,18),
    (1,12,18), (1,12,22), (2,5,24), (3,15,32), (1,9,36), (1,34,44), (1,3,48), (1,8,50), (1,40,52),
    (3,8,53), (1,1,56), (3,15,64), (1,53,64), (3,55,65), (1,9,68), (1,41,69), (1,37,72),
    (1,38,72), (1,36,74), (1,66,76), (1,3,80), (1,68,82), (1,1,84), (3,4,89), (2,32,91),
    (2,40,91), (6,53,95), (1,55,97), (1,35,112), (1,67,112)] [(28,1,7), (2,16,7), (1,36,7),
    (1,64,7), (2,80,7), (1,81,7), (2,96,7), (2,104,7), (10,7,11), (2,17,11), (2,20,11), (1,33,11),
    (2,48,11), (1,49,11), (5,53,11), (1,73,11), (7,89,11), (2,96,11), (2,100,11), (16,1,52),
    (7,7,52), (2,10,52), (1,34,52), (1,42,52), (2,66,52), (1,72,52), (1,88,52), (4,89,52),
    (3,90,52), (1,97,52), (1,122,52), (15,1,88), (4,2,88), (2,6,88), (11,7,88), (2,33,88),
    (1,34,88), (1,68,88), (1,70,88), (2,98,88)])) (.split 5 (.split 1 (.leaf 1 [(2,15,16),
    (2,12,18), (1,8,37), (1,17,40), (1,4,42), (1,3,48), (1,40,50), (1,8,54), (2,15,64), (3,55,64),
    (1,44,65), (1,4,66), (1,17,68), (1,55,68), (1,8,70), (1,38,72), (1,3,80), (1,4,82), (4,32,91),
    (6,52,95), (2,15,96), (1,76,98), (1,35,112), (1,67,112), (2,2,124), (1,81,124), (2,97,124),
    (1,98,124)] [(26,0,7), (2,20,7), (2,24,7), (1,32,7), (1,68,7), (1,72,7), (2,80,7), (1,84,7),
    (2,100,7), (2,104,7), (8,7,11), (2,16,11), (3,36,11), (1,40,11), (2,48,11), (5,52,11),
    (1,56,11), (1,72,11), (7,88,11), (2,96,11), (10,0,52), (1,2,52), (7,7,52), (1,8,52), (2,9,52),
    (2,10,52), (1,34,52), (1,41,52), (1,49,52), (2,65,52), (2,66,52), (1,74,52), (8,88,52),
    (1,121,52), (14,0,88), (1,2,88), (1,4,88), (2,6,88), (11,7,88), (3,33,88), (2,34,88),
    (1,69,88), (1,70,88), (1,73,88)]) (.leaf 2 [(8,1,4), (2,1,12), (8,15,16), (2,1,20), (2,8,20),
    (2,21,24), (2,1,28), (6,15,32), (1,38,40), (2,36,41), (1,2,44), (1,3,48), (1,9,48), (1,1,50),
    (1,40,50), (3,8,53), (1,1,56), (1,2,56), (1,34,60), (2,15,64), (8,55,64), (2,12,66),
    (1,35,67), (1,18,68), (2,37,72), (2,36,73), (2,36,74), (2,1,76), (1,67,80), (1,35,81),
    (1,1,82), (1,68,82), (2,1,84), (4,1,88), (2,68,89), (2,33,91), (4,40,91), (12,52,95),
    (2,91,97), (1,44,98), (1,15,99), (1,42,100), (3,3,112), (1,34,112), (8,1,124), (4,2,124),
    (3,98,124)] [(57,0,7), (4,17,7), (2,32,7), (2,65,7), (4,72,7), (5,80,7), (1,81,7), (4,96,7),
    (4,104,7), (21,7,11), (2,18,11), (2,24,11), (2,32,11), (4,48,11), (2,49,11), (10,52,11),
    (2,65,11), (14,88,11), (4,96,11), (3,100,11), (20,0,52), (5,1,52), (2,2,52), (14,7,52),
    (3,8,52), (3,9,52), (4,10,52), (1,42,52), (2,65,52), (3,66,52), (19,88,52), (2,97,52),
    (1,114,52), (35,0,88), (4,6,88), (22,7,88), (2,13,88), (1,18,88), (4,33,88), (4,34,88),
    (1,38,88), (1,66,88), (2,68,88), (2,69,88), (2,70,88)])) (.leaf 2 [(4,15,17), (4,12,18),
    (4,5,24), (6,15,33), (1,5,40), (2,36,42), (1,1,44), (2,3,48), (2,8,50), (5,8,53), (2,1,56),
    (1,9,60), (2,34,60), (4,15,64), (2,53,64), (2,55,64), (1,9,65), (2,4,66), (1,8,66), (1,44,66),
    (6,55,68), (1,6,72), (3,65,72), (2,5,73), (2,36,73), (2,37,73), (2,36,74), (1,34,76),
    (1,66,76), (2,3,80), (2,4,81), (2,4,82), (6,5,88), (8,32,91), (12,52,95), (2,35,112),
    (2,67,112), (6,2,124), (8,5,124), (1,6,124)] [(54,0,7), (4,16,7), (2,32,7), (2,64,7),
    (2,72,7), (4,80,7), (2,84,7), (4,96,7), (4,104,7), (18,7,11), (4,16,11), (4,20,11), (2,41,11),
    (4,48,11), (2,49,11), (10,52,11), (2,65,11), (14,88,11), (4,96,11), (4,100,11), (20,0,52),
    (9,5,52), (14,7,52), (4,10,52), (2,38,52), (5,40,52), (1,66,52), (2,69,52), (1,74,52),
    (19,88,52), (3,98,52), (37,0,88), (2,2,88), (2,4,88), (2,6,88), (22,7,88), (2,9,88),
    (3,34,88), (4,70,88), (4,97,88), (1,98,88)])))

lemma conf4_ok : conf4.ok 7 = true := by decide +kernel

def conf5 : Conf where
  G := [7,11,52,112]
  ws := [3,3,4,2,3,3,2]
  al := 1
  be := 10
  c :=
  (.split 1 (.split 2 (.split 7 (.split 11 (.leaf 1 [] [(10,0,7), (4,3,7), (6,4,7), (3,5,7),
    (3,6,7), (4,12,7), (6,16,7), (3,20,7), (5,24,7), (3,32,7), (3,40,7), (4,43,7), (4,48,7),
    (6,64,7), (4,68,7), (1,69,7), (4,72,7), (2,80,7), (2,81,7), (2,82,7), (1,84,7), (3,88,7),
    (3,96,7), (2,98,7), (3,104,7), (1,107,7), (2,112,7), (2,124,7), (8,8,11), (5,9,11), (5,10,11),
    (1,16,11), (4,32,11), (3,33,11), (4,34,11), (1,49,11), (1,50,11), (3,52,11), (1,53,11),
    (4,55,11), (2,56,11), (1,66,11), (3,80,11), (2,87,11), (2,96,11), (2,97,11), (1,100,11),
    (3,119,11), (1,13,52), (1,14,52), (4,17,52), (3,18,52), (6,23,52), (2,26,52), (3,36,52),
    (2,40,52), (2,41,52), (2,42,52), (2,64,52), (5,65,52), (4,66,52), (1,70,52), (9,71,52),
    (2,72,52), (1,75,52), (2,76,52), (2,121,52), (2,15,112), (1,18,112), (1,19,112), (2,25,112),
    (1,28,112), (1,33,112), (1,35,112), (6,43,112), (1,44,112), (2,47,112), (2,67,112),
    (3,73,112), (3,74,112)]) (.leaf 1 [(1,8,17), (2,15,32), (1,12,33), (2,12,34), (1,8,49),
    (1,12,50), (1,18,56), (1,31,64), (1,8,66), (1,18,68), (2,33,68), (1,40,68), (1,8,69),
    (1,23,72), (2,40,76), (1,15,82), (2,15,97), (2,15,98)] [(10,0,7), (4,3,7), (6,4,7), (3,5,7),
    (3,6,7), (19,11,7), (6,16,7), (5,24,7), (1,28,7), (4,32,7), (3,36,7), (2,40,7), (1,44,7),
    (7,64,7), (4,72,7), (2,80,7), (2,81,7), (1,82,7), (3,88,7), (5,96,7), (2,108,7), (2,112,7),
    (1,116,7), (1,16,11), (1,32,11), (4,48,11), (3,80,11), (1,84,11), (1,100,11), (3,104,11),
    (4,8,52), (5,9,52), (4,10,52), (8,11,52), (3,17,52), (1,18,52), (2,23,52), (2,34,52),
    (4,39,52), (5,65,52), (4,66,52), (1,70,52), (5,71,52), (1,72,52), (3,73,52), (4,74,52),
    (1,120,52), (3,121,52), (2,122,52), (1,10,112), (6,11,112), (1,13,112), (1,14,112),
    (10,15,112), (1,18,112), (1,19,112), (3,20,112), (3,25,112), (2,26,112), (1,33,112),
    (1,35,112), (2,41,112), (2,42,112), (1,56,112), (2,60,112), (2,67,112)])) (.split 12 (.split 5
    (.leaf 2 [(12,4,8), (4,15,16), (2,15,32), (2,8,33), (2,24,33), (2,16,35), (4,6,40), (2,11,44),
    (2,3,48), (2,11,48), (1,24,50), (2,15,64), (2,19,64), (4,24,64), (4,36,64), (5,15,65),
    (1,36,65), (2,32,67), (4,18,68), (2,24,68), (2,34,68), (1,24,69), (1,36,70), (2,6,72),
    (1,69,72), (2,32,76), (1,50,76), (2,15,81), (2,15,97), (2,54,120), (1,70,124)] [(6,16,7),
    (6,32,7), (6,40,7), (4,64,7), (1,76,7), (10,80,7), (10,88,7), (8,96,7), (2,97,7), (6,104,7),
    (57,7,11), (2,16,11), (6,20,11), (2,32,11), (4,48,11), (2,56,11), (2,81,11), (4,82,11),
    (2,84,11), (2,96,11), (4,98,11), (6,100,11), (12,112,11), (4,0,52), (12,7,52), (10,9,52),
    (10,10,52), (16,15,52), (4,17,52), (2,18,52), (4,25,52), (2,28,52), (6,34,52), (6,41,52),
    (2,49,52), (2,56,52), (4,65,52), (10,66,52), (9,72,52), (6,113,52), (8,122,52), (8,0,112),
    (6,3,112), (16,7,112), (2,8,112), (2,13,112), (2,14,112), (20,15,112), (4,17,112), (2,18,112),
    (4,26,112), (4,33,112), (4,42,112), (4,52,112), (10,61,112), (2,67,112), (6,73,112),
    (6,74,112)]) (.leaf 1 [(6,4,8), (1,15,16), (3,15,17), (2,5,24), (2,15,32), (1,24,33),
    (2,6,40), (1,5,41), (1,5,44), (1,3,48), (1,34,49), (1,8,50), (1,8,53), (2,5,64), (1,15,64),
    (1,16,64), (1,25,64), (1,5,65), (1,18,65), (2,20,65), (1,28,66), (1,33,67), (2,34,68),
    (2,32,69), (1,40,69), (1,47,71), (1,5,72), (1,35,72), (1,16,76), (1,17,76), (4,15,80),
    (1,5,89), (2,15,98), (2,62,112), (2,24,117), (1,41,117), (1,56,117)] [(3,16,7), (3,32,7),
    (1,43,7), (6,53,7), (3,64,7), (2,80,7), (2,81,7), (1,84,7), (3,88,7), (5,96,7), (3,104,7),
    (8,117,7), (4,0,11), (33,5,11), (1,16,11), (1,20,11), (2,33,11), (3,36,11), (3,48,11),
    (1,56,11), (2,68,11), (1,70,11), (2,82,11), (2,97,11), (1,100,11), (2,0,52), (10,5,52),
    (2,9,52), (5,10,52), (1,13,52), (8,15,52), (3,18,52), (1,25,52), (2,26,52), (2,40,52),
    (4,66,52), (4,72,52), (3,73,52), (2,74,52), (3,3,112), (17,5,112), (1,6,112), (3,9,112),
    (6,11,112), (1,14,112), (10,15,112), (1,34,112), (2,42,112), (2,52,112), (1,65,112),
    (1,67,112), (1,74,112)])) (.split 3 (.split 5 (.leaf 2 [(5,8,16), (3,15,16), (2,12,17),
    (1,4,18), (1,12,18), (2,12,25), (3,4,26), (2,11,28), (5,15,32), (4,12,34), (4,4,41),
    (2,11,48), (2,25,48), (2,8,50), (6,17,60), (6,18,60), (2,33,60), (4,34,60), (8,15,64),
    (2,24,64), (2,44,64), (2,12,65), (2,60,65), (1,20,66), (2,24,68), (6,43,68), (2,56,69),
    (9,24,72), (1,36,72), (2,40,72), (2,12,74), (3,32,76), (1,42,76), (4,4,81), (3,12,82),
    (4,12,98), (2,9,124), (8,10,124), (1,26,124), (3,42,124)] [(56,12,7), (6,16,7), (6,32,7),
    (4,64,7), (10,80,7), (12,88,7), (10,96,7), (2,104,7), (4,108,7), (5,20,11), (2,24,11),
    (5,36,11), (8,40,11), (4,48,11), (2,56,11), (1,82,11), (2,84,11), (5,88,11), (2,100,11),
    (6,104,11), (12,112,11), (6,6,52), (12,7,52), (2,9,52), (24,12,52), (16,15,52), (6,33,52),
    (6,65,52), (7,66,52), (2,70,52), (6,73,52), (4,97,52), (4,112,52), (12,0,112), (16,7,112),
    (6,9,112), (2,10,112), (22,12,112), (2,13,112), (2,14,112), (20,15,112), (2,19,112),
    (1,22,112), (2,35,112), (2,49,112), (2,66,112), (4,67,112), (4,74,112)]) (.leaf 1 [(1,5,12),
    (2,15,16), (2,5,24), (2,4,26), (2,5,32), (1,8,32), (1,13,32), (1,9,36), (2,4,42), (1,6,48),
    (1,9,48), (1,8,50), (2,11,56), (5,5,60), (2,34,60), (1,13,64), (1,28,64), (2,31,64),
    (1,33,64), (3,15,65), (1,20,65), (5,60,66), (1,17,68), (2,33,68), (1,40,68), (1,41,71),
    (1,17,72), (1,33,72), (2,36,72), (2,37,72), (2,20,73), (1,44,73), (1,12,74), (2,17,76),
    (2,12,82), (2,12,98), (2,5,108), (7,5,124)] [(26,12,7), (4,16,7), (2,24,7), (2,25,7),
    (3,32,7), (5,40,7), (6,53,7), (3,64,7), (4,80,7), (3,88,7), (1,89,7), (5,96,7), (3,104,7),
    (1,105,7), (1,109,7), (8,117,7), (4,0,11), (1,16,11), (1,41,11), (2,48,11), (1,69,11),
    (1,80,11), (2,81,11), (1,84,11), (3,97,11), (1,100,11), (2,112,11), (9,5,52), (2,6,52),
    (2,10,52), (14,12,52), (1,14,52), (8,15,52), (2,34,52), (2,74,52), (2,114,52), (2,4,112),
    (13,5,112), (3,9,112), (3,10,112), (4,11,112), (11,12,112), (10,15,112), (4,18,112),
    (1,19,112), (1,35,112), (1,49,112), (2,54,112), (2,67,112)])) (.split 5 (.leaf 2 [(1,15,16),
    (4,12,25), (4,4,26), (4,12,34), (4,12,41), (4,3,48), (2,8,49), (2,8,50), (6,6,60), (8,17,60),
    (4,18,60), (2,19,64), (8,32,64), (2,47,64), (2,12,65), (4,60,65), (2,60,66), (4,12,67),
    (2,16,68), (2,20,71), (3,27,72), (2,28,72), (1,42,72), (3,12,74), (4,20,75), (2,44,75),
    (2,35,76), (2,47,76), (1,24,78), (4,4,81), (3,12,82), (2,3,96), (2,12,96), (6,15,96),
    (4,12,98), (1,12,106), (2,14,112), (4,10,124), (3,42,124)] [(47,12,7), (6,16,7), (9,24,7),
    (6,32,7), (8,40,7), (4,64,7), (2,68,7), (8,80,7), (6,88,7), (8,96,7), (2,100,7), (8,3,11),
    (5,16,11), (6,36,11), (2,40,11), (4,48,11), (4,56,11), (4,68,11), (6,72,11), (2,80,11),
    (1,82,11), (4,84,11), (6,104,11), (12,3,52), (28,12,52), (2,13,52), (16,15,52), (4,18,52),
    (6,33,52), (4,34,52), (4,65,52), (6,66,52), (2,69,52), (2,70,52), (6,73,52), (3,74,52),
    (4,97,52), (16,115,52), (4,121,52), (24,3,112), (4,4,112), (10,9,112), (6,10,112),
    (12,11,112), (15,12,112), (20,15,112), (2,33,112), (2,54,112), (2,66,112)]) (.leaf 1
    [(2,12,18), (1,9,23), (2,4,25), (5,15,32), (3,5,40), (1,4,42), (1,12,42), (2,3,48), (1,8,49),
    (1,8,50), (5,5,60), (3,6,60), (1,18,60), (5,15,64), (1,28,64), (1,20,65), (1,35,65),
    (2,36,65), (1,45,65), (1,12,66), (1,12,67), (1,17,67), (1,9,68), (1,20,68), (1,40,68),
    (1,41,68), (1,16,69), (3,4,72), (1,19,72), (1,40,72), (1,20,73), (1,36,73), (1,44,73),
    (3,17,76), (2,33,76), (2,16,79), (2,12,82), (1,12,97), (1,12,98), (1,34,112), (7,5,124),
    (2,10,124), (1,18,124), (2,26,124)] [(30,12,7), (4,16,7), (4,24,7), (2,32,7), (1,33,7),
    (2,64,7), (5,80,7), (3,88,7), (3,96,7), (1,98,7), (1,100,7), (4,104,7), (3,109,7), (4,3,11),
    (1,24,11), (1,41,11), (2,48,11), (2,56,11), (2,81,11), (2,84,11), (2,96,11), (1,97,11),
    (6,3,52), (3,5,52), (11,12,52), (1,14,52), (8,15,52), (3,34,52), (4,66,52), (1,70,52),
    (2,74,52), (2,112,52), (8,115,52), (1,0,112), (12,3,112), (5,5,112), (3,9,112), (3,10,112),
    (6,11,112), (16,12,112), (10,15,112), (1,33,112)]))))) (.split 12 (.split 4 (.leaf 2
    [(7,15,18), (3,2,20), (3,5,24), (2,6,24), (2,2,28), (8,15,32), (2,24,33), (3,5,40), (4,6,40),
    (2,3,48), (2,2,49), (10,8,54), (2,2,56), (7,15,64), (1,16,64), (2,22,64), (2,44,64),
    (2,20,65), (4,16,66), (3,34,66), (1,36,66), (2,16,67), (2,34,67), (2,26,68), (3,34,68),
    (2,42,68), (2,40,70), (1,20,72), (3,54,72), (4,36,74), (1,18,75), (1,35,75), (2,2,76),
    (1,16,76), (1,22,76), (8,15,82), (2,2,84), (6,15,98), (2,60,112), (2,56,113), (2,72,113),
    (2,17,114), (4,10,118), (2,26,118), (1,42,118), (20,11,119)] [(88,2,7), (6,16,7), (3,24,7),
    (6,32,7), (1,40,7), (4,64,7), (10,80,7), (6,88,7), (10,96,7), (6,104,7), (16,2,11), (40,7,11),
    (2,19,11), (1,35,11), (1,36,11), (1,42,11), (6,48,11), (2,50,11), (16,54,11), (2,66,11),
    (1,68,11), (1,80,11), (4,81,11), (4,97,11), (1,98,11), (2,100,11), (12,114,11), (35,2,52),
    (12,7,52), (6,8,52), (10,9,52), (6,17,52), (4,41,52), (8,65,52), (2,69,52), (6,72,52),
    (6,73,52), (2,74,52), (4,112,52), (17,114,52), (2,121,52), (2,0,112), (33,2,112), (6,3,112),
    (36,7,112), (6,10,112), (2,13,112), (2,14,112), (4,25,112), (6,33,112), (4,61,112)]) (.leaf 2
    [(16,4,8), (8,15,16), (6,15,18), (4,4,26), (9,15,32), (2,5,40), (4,6,40), (2,2,49), (2,3,50),
    (8,24,54), (2,2,56), (2,5,56), (8,15,64), (2,31,64), (2,44,64), (1,15,65), (2,20,65),
    (2,17,66), (4,20,66), (1,28,66), (1,33,66), (2,35,66), (2,47,67), (2,31,68), (4,33,68),
    (2,34,68), (2,5,72), (1,28,72), (3,36,72), (2,4,74), (2,18,76), (2,54,76), (3,34,79),
    (2,15,82), (2,4,98), (1,15,99), (3,2,108), (2,13,112), (8,10,116), (2,24,116), (1,33,116),
    (20,11,119)] [(87,2,7), (6,16,7), (3,32,7), (3,34,7), (4,64,7), (4,80,7), (4,81,7), (2,82,7),
    (6,88,7), (4,96,7), (4,97,7), (2,98,7), (6,104,7), (16,2,11), (39,7,11), (2,19,11), (2,32,11),
    (3,36,11), (8,48,11), (16,54,11), (2,70,11), (6,80,11), (2,84,11), (6,96,11), (2,100,11),
    (12,114,11), (32,2,52), (12,7,52), (10,9,52), (2,14,52), (6,17,52), (4,25,52), (4,40,52),
    (7,65,52), (2,69,52), (6,72,52), (6,73,52), (4,74,52), (10,114,52), (20,0,112), (24,2,112),
    (6,3,112), (15,4,112), (36,7,112), (2,10,112), (2,33,112), (4,41,112), (4,42,112), (6,61,112),
    (2,67,112)])) (.split 3 (.leaf 2 [(6,2,12), (5,4,17), (1,12,17), (2,15,18), (2,14,20),
    (2,6,24), (4,12,25), (6,14,32), (2,12,33), (2,6,34), (4,12,34), (2,12,41), (2,6,42),
    (2,10,48), (2,35,48), (2,2,49), (10,12,54), (2,9,56), (2,28,64), (2,38,64), (2,42,64),
    (2,44,64), (2,46,64), (5,4,65), (4,20,66), (6,40,66), (2,10,68), (2,8,69), (5,60,69),
    (2,32,70), (2,26,71), (4,16,72), (6,46,72), (2,26,74), (4,27,74), (4,18,76), (2,12,81),
    (4,12,82), (2,2,97), (2,4,97), (2,13,112), (2,17,114), (14,12,118), (20,11,119), (6,33,124)]
    [(54,2,7), (6,16,7), (8,24,7), (6,32,7), (4,40,7), (6,64,7), (2,72,7), (8,80,7), (2,84,7),
    (10,88,7), (2,90,7), (8,96,7), (2,100,7), (6,104,7), (8,106,7), (16,2,11), (6,7,11),
    (4,16,11), (2,18,11), (2,34,11), (6,36,11), (4,48,11), (2,50,11), (16,54,11), (2,56,11),
    (6,68,11), (2,80,11), (2,96,11), (4,98,11), (12,114,11), (32,2,52), (6,5,52), (12,7,52),
    (8,9,52), (9,12,52), (2,41,52), (5,65,52), (4,112,52), (24,114,52), (2,0,112), (40,2,112),
    (36,7,112), (6,10,112), (14,12,112), (2,19,112), (5,21,112), (1,29,112), (4,67,112),
    (6,73,112), (2,81,112)]) (.leaf 2 [(17,2,12), (4,14,16), (8,15,16), (4,12,17), (8,14,32),
    (1,14,36), (4,4,41), (2,3,48), (2,8,49), (2,3,50), (10,12,54), (2,2,56), (3,5,60), (6,33,60),
    (6,14,64), (2,19,64), (2,24,64), (2,26,64), (1,36,65), (4,20,66), (2,28,66), (4,36,66),
    (2,32,67), (2,42,67), (2,24,68), (1,25,68), (5,46,68), (2,8,69), (2,24,70), (4,18,72),
    (2,39,74), (4,32,76), (4,24,78), (2,35,79), (2,42,79), (4,4,81), (3,12,97), (1,12,98),
    (2,2,108), (2,13,112), (14,12,118), (20,11,119), (4,9,124), (2,25,124)] [(60,2,7), (2,16,7),
    (4,18,7), (8,34,7), (8,40,7), (2,44,7), (4,64,7), (8,72,7), (4,74,7), (4,80,7), (4,82,7),
    (2,84,7), (8,88,7), (6,90,7), (9,96,7), (1,97,7), (6,104,7), (16,2,11), (12,7,11), (2,20,11),
    (2,26,11), (2,40,11), (6,48,11), (16,54,11), (2,56,11), (6,80,11), (1,96,11), (3,98,11),
    (2,100,11), (12,114,11), (32,2,52), (2,5,52), (12,7,52), (13,12,52), (4,17,52), (1,25,52),
    (9,65,52), (6,73,52), (2,112,52), (24,114,52), (38,2,112), (8,3,112), (2,4,112), (1,5,112),
    (36,7,112), (6,9,112), (6,10,112), (14,12,112), (2,33,112)])))) (.split 12 (.split 9 (.split 2
    (.leaf 1 [(8,1,8), (2,15,16), (4,15,17), (3,15,18), (1,1,20), (1,5,24), (1,1,28), (5,15,32),
    (1,5,40), (1,18,40), (1,4,42), (1,1,44), (1,3,48), (1,1,50), (3,24,53), (1,1,56), (1,4,56),
    (1,21,64), (4,31,64), (3,15,65), (1,35,65), (1,36,65), (2,20,66), (1,16,67), (3,33,68),
    (1,34,68), (2,53,72), (1,36,73), (1,36,75), (1,1,76), (1,16,76), (1,4,81), (1,5,88),
    (2,15,98), (1,4,104), (2,3,112), (3,40,113), (2,41,117), (10,11,119)] [(45,1,7), (2,16,7),
    (1,19,7), (2,32,7), (1,33,7), (2,64,7), (5,80,7), (2,88,7), (4,96,7), (1,100,7), (2,104,7),
    (8,1,11), (21,7,11), (1,16,11), (1,34,11), (3,48,11), (1,49,11), (8,53,11), (1,64,11),
    (1,69,11), (1,81,11), (2,82,11), (1,84,11), (1,96,11), (2,97,11), (2,101,11), (6,113,11),
    (16,1,52), (3,6,52), (6,7,52), (2,10,52), (1,24,52), (2,25,52), (2,26,52), (1,34,52),
    (1,42,52), (3,66,52), (1,70,52), (4,72,52), (2,73,52), (3,74,52), (7,113,52), (17,1,112),
    (1,3,112), (2,4,112), (18,7,112), (3,10,112), (1,13,112), (1,14,112), (1,34,112), (1,54,112),
    (1,67,112)]) (.leaf 1 [(8,1,8), (4,15,17), (1,15,19), (2,5,24), (1,6,24), (1,2,28), (5,15,32),
    (1,6,33), (1,4,42), (1,6,44), (1,3,48), (1,1,50), (2,40,53), (2,24,54), (1,40,54), (1,2,56),
    (1,53,56), (5,15,64), (2,34,64), (1,35,64), (2,16,65), (1,18,65), (2,20,65), (1,5,66),
    (3,36,66), (2,27,67), (1,18,68), (2,33,68), (1,43,68), (1,33,69), (1,16,70), (1,53,72),
    (1,1,76), (1,2,76), (1,20,79), (3,15,81), (2,15,82), (3,1,88), (3,4,89), (3,15,98), (1,4,104),
    (1,13,112), (4,2,113), (3,72,113), (2,25,117), (2,10,118), (10,11,119)] [(49,1,7), (3,16,7),
    (2,32,7), (1,66,7), (5,80,7), (2,96,7), (2,97,7), (1,98,7), (8,1,11), (25,7,11), (1,16,11),
    (2,18,11), (2,34,11), (3,48,11), (1,49,11), (8,53,11), (1,81,11), (1,84,11), (3,96,11),
    (1,100,11), (1,101,11), (1,102,11), (6,113,11), (15,1,52), (13,2,52), (6,7,52), (1,14,52),
    (2,26,52), (2,40,52), (2,41,52), (1,42,52), (2,72,52), (3,73,52), (3,74,52), (2,104,52),
    (1,112,52), (7,113,52), (21,1,112), (1,2,112), (1,4,112), (18,7,112), (3,10,112), (7,54,112),
    (2,62,112)])) (.leaf 3 [(18,4,8), (1,14,16), (8,15,18), (6,9,20), (3,18,28), (12,15,32),
    (6,9,33), (2,15,35), (1,17,35), (1,1,36), (6,9,36), (6,6,40), (2,3,48), (1,9,48), (3,1,50),
    (2,1,56), (3,34,56), (9,5,64), (2,31,64), (3,44,64), (3,15,65), (7,34,65), (3,20,66),
    (2,36,66), (4,23,67), (3,33,68), (9,41,68), (4,16,69), (8,17,69), (3,40,70), (3,6,72),
    (3,17,72), (1,37,72), (2,40,72), (6,25,75), (3,41,75), (3,1,76), (3,16,76), (7,15,80),
    (3,1,82), (3,15,82), (3,1,84), (9,9,85), (3,13,89), (4,15,96), (6,15,98), (3,1,100),
    (9,9,113), (6,26,116), (6,42,116), (21,9,117), (30,11,119), (7,2,124)] [(123,1,7), (13,16,7),
    (9,24,7), (9,32,7), (1,40,7), (6,64,7), (9,73,7), (5,80,7), (6,81,7), (9,88,7), (11,96,7),
    (4,97,7), (11,104,7), (24,1,11), (51,7,11), (3,19,11), (3,33,11), (9,48,11), (3,49,11),
    (24,53,11), (4,64,11), (5,65,11), (3,80,11), (2,97,11), (4,99,11), (18,113,11), (33,1,52),
    (14,2,52), (18,7,52), (15,9,52), (15,10,52), (6,24,52), (10,66,52), (9,72,52), (18,112,52),
    (36,113,52), (10,120,52), (12,0,112), (66,1,112), (10,3,112), (54,7,112), (6,8,112),
    (2,14,112), (1,18,112), (2,34,112), (3,40,112), (5,54,112), (1,56,112), (2,67,112),
    (9,74,112)])) (.split 6 (.split 3 (.leaf 2 [(14,1,2), (5,1,12), (5,15,17), (2,12,18),
    (4,5,24), (2,4,26), (1,8,32), (4,12,34), (5,13,40), (2,1,44), (2,34,49), (2,1,50), (10,12,53),
    (2,1,56), (2,26,56), (4,18,60), (2,13,64), (8,15,64), (3,4,65), (4,36,65), (3,45,65),
    (2,12,66), (4,60,66), (3,17,68), (2,24,68), (3,25,68), (1,16,69), (4,24,69), (2,28,71),
    (7,4,72), (5,16,72), (1,31,73), (5,39,73), (1,25,76), (2,32,76), (8,33,76), (2,1,98),
    (2,35,112), (6,8,113), (14,12,117), (20,11,119), (4,10,124)] [(65,1,7), (6,16,7), (11,32,7),
    (6,40,7), (2,41,7), (6,64,7), (8,80,7), (2,84,7), (11,88,7), (10,96,7), (4,104,7), (3,109,7),
    (16,1,11), (17,7,11), (2,16,11), (6,20,11), (2,36,11), (2,41,11), (8,48,11), (16,53,11),
    (2,80,11), (4,81,11), (4,97,11), (2,100,11), (2,104,11), (12,113,11), (2,0,52), (32,1,52),
    (12,7,52), (6,10,52), (12,12,52), (2,18,52), (2,34,52), (2,66,52), (2,70,52), (4,74,52),
    (4,82,52), (2,98,52), (2,112,52), (24,113,52), (44,1,112), (36,7,112), (12,12,112),
    (2,14,112), (2,19,112), (4,42,112), (2,52,112), (2,66,112), (4,67,112), (2,74,112)]) (.leaf 1
    [(5,2,4), (2,1,12), (2,15,16), (2,12,18), (1,5,24), (1,13,24), (1,12,32), (2,13,32),
    (1,15,32), (4,15,33), (2,12,42), (1,3,48), (1,3,49), (1,8,50), (5,12,53), (1,1,56), (2,2,60),
    (2,18,60), (2,3,64), (5,15,64), (1,19,64), (1,3,65), (1,4,65), (1,12,65), (2,36,65),
    (1,12,66), (2,5,67), (1,25,67), (1,32,67), (1,40,67), (1,17,68), (1,24,68), (1,25,68),
    (1,40,68), (1,16,69), (1,28,69), (1,12,72), (3,47,72), (1,36,73), (2,44,73), (2,17,76),
    (1,41,76), (1,16,79), (2,24,79), (2,12,82), (2,12,98), (1,14,112), (7,12,117), (10,11,119),
    (2,10,124), (1,26,124)] [(38,1,7), (3,16,7), (2,32,7), (1,35,7), (3,40,7), (2,72,7), (3,80,7),
    (2,81,7), (3,88,7), (5,96,7), (3,104,7), (8,1,11), (14,7,11), (1,17,11), (3,20,11), (1,41,11),
    (3,48,11), (8,53,11), (1,56,11), (2,80,11), (1,84,11), (2,97,11), (1,100,11), (6,113,11),
    (1,0,52), (16,1,52), (6,7,52), (6,12,52), (1,26,52), (3,34,52), (4,66,52), (1,70,52),
    (3,74,52), (1,112,52), (12,113,52), (19,1,112), (4,3,112), (18,7,112), (3,9,112), (3,10,112),
    (7,12,112), (1,34,112), (1,52,112)])) (.leaf 1 [(10,1,12), (5,6,12), (2,13,16), (2,14,16),
    (2,5,17), (1,12,19), (1,6,32), (2,13,32), (1,9,34), (2,3,36), (2,4,42), (1,2,49), (1,1,50),
    (5,12,53), (5,12,54), (1,1,56), (1,2,56), (1,13,64), (2,14,64), (2,21,64), (3,32,64),
    (2,24,65), (1,28,65), (1,34,65), (1,44,65), (4,13,66), (1,17,66), (2,41,67), (2,3,68),
    (1,25,68), (1,35,68), (1,36,69), (1,8,70), (2,20,72), (3,33,72), (1,38,72), (1,20,73),
    (1,24,73), (1,34,73), (3,6,74), (1,17,76), (1,32,76), (4,18,78), (1,34,78), (1,4,82),
    (1,6,84), (2,13,96), (2,14,96), (1,4,97), (1,12,97), (2,4,98), (4,2,113), (7,12,117),
    (7,12,118), (10,11,119)] [(26,1,7), (3,16,7), (2,24,7), (2,26,7), (1,33,7), (5,40,7),
    (2,80,7), (2,81,7), (1,82,7), (3,88,7), (3,89,7), (1,92,7), (4,96,7), (3,104,7), (3,105,7),
    (8,1,11), (2,7,11), (1,25,11), (4,48,11), (8,53,11), (3,80,11), (1,100,11), (6,113,11),
    (16,1,52), (8,6,52), (6,7,52), (2,12,52), (2,112,52), (12,113,52), (23,1,112), (1,2,112),
    (12,6,112), (18,7,112), (3,9,112), (3,10,112), (4,12,112)]))))

lemma conf5_ok : conf5.ok 7 = true := by decide +kernel

def conf6 : Conf where
  G := [7,25,42,76]
  ws := [2,2,2,3,1,1,1]
  al := 1
  be := 6
  c :=
  (.split 0 (.split 1 (.split 2 (.leaf 2 [(1,5,8)] [(4,8,7), (2,12,7), (10,16,7), (4,20,7),
    (2,24,7), (2,35,7), (4,40,7), (4,48,7), (2,64,7), (4,72,7), (5,76,7), (4,80,7), (2,88,7),
    (2,89,7), (4,96,7), (8,108,7), (6,112,7), (2,121,7), (2,123,7), (2,125,7), (4,3,25), (4,4,25),
    (4,6,25), (2,18,25), (2,22,25), (2,32,25), (6,34,25), (6,36,25), (4,64,25), (2,66,25),
    (2,67,25), (2,70,25), (2,82,25), (4,96,25), (4,98,25), (4,100,25), (2,110,25), (2,113,25),
    (2,114,25), (2,116,25), (4,4,42), (2,5,42), (2,20,42), (2,21,42), (8,23,42), (4,33,42),
    (2,37,42), (4,52,42), (2,56,42), (6,65,42), (2,66,42), (6,68,42), (1,69,42), (1,79,42),
    (4,80,42), (4,81,42), (4,84,42), (4,95,42), (1,5,76), (1,8,76), (2,9,76), (2,10,76),
    (6,17,76), (4,18,76), (2,19,76), (4,23,76), (2,24,76), (2,27,76), (8,32,76), (2,33,76),
    (2,38,76), (4,48,76), (4,49,76), (4,50,76), (4,64,76), (2,66,76), (1,69,76), (2,82,76),
    (4,97,76), (2,104,76)]) (.leaf 1 [(1,5,8), (1,2,9), (1,2,12), (1,6,24), (1,22,24), (1,33,40),
    (1,37,40), (1,36,41), (5,27,47), (1,38,49), (1,21,50), (1,20,56), (3,27,64), (2,59,64),
    (2,59,66), (1,49,68), (1,48,70), (1,3,72), (1,67,72), (1,48,78), (5,42,79), (1,50,81),
    (1,2,88), (1,32,93), (1,97,104), (6,31,110)] [(28,2,7), (2,8,7), (1,10,7), (1,19,7), (1,32,7),
    (1,66,7), (1,80,7), (1,81,7), (1,96,7), (1,98,7), (2,112,7), (1,116,7), (10,2,25), (2,4,25),
    (10,7,25), (1,32,25), (2,36,25), (7,42,25), (1,52,25), (1,68,25), (5,78,25), (1,80,25),
    (2,96,25), (2,100,25), (12,2,42), (1,3,42), (2,4,42), (9,7,42), (1,16,42), (2,20,42),
    (1,35,42), (1,52,42), (3,65,42), (9,78,42), (2,80,42), (2,84,42), (1,96,42), (17,2,76),
    (1,5,76), (9,7,76), (1,16,76), (3,17,76), (3,18,76), (1,32,76), (2,33,76), (1,48,76),
    (1,69,76), (1,97,76), (1,112,76), (1,113,76), (1,114,76)])) (.leaf 1 [(1,5,9), (1,1,10),
    (1,6,12), (1,6,16), (2,22,24), (1,17,38), (1,5,40), (1,37,40), (5,25,47), (2,29,48),
    (1,52,56), (3,43,64), (2,59,64), (1,50,65), (1,17,66), (1,50,68), (1,17,70), (2,3,72),
    (5,25,79), (1,69,83), (1,2,88), (1,19,89), (3,32,93), (1,21,96), (1,16,98), (1,1,104),
    (6,31,111)] [(28,1,7), (3,8,7), (1,16,7), (1,32,7), (1,49,7), (1,68,7), (2,97,7), (1,112,7),
    (1,113,7), (1,114,7), (10,1,25), (2,2,25), (4,4,25), (10,7,25), (1,32,25), (5,43,25),
    (1,52,25), (2,65,25), (6,77,25), (2,82,25), (2,96,25), (10,1,42), (9,7,42), (1,16,42),
    (3,20,42), (2,36,42), (1,66,42), (1,68,42), (11,77,42), (2,81,42), (2,84,42), (2,100,42),
    (2,112,42), (1,116,42), (19,1,76), (1,2,76), (9,7,76), (1,16,76), (3,18,76), (3,33,76),
    (1,36,76), (2,48,76), (1,49,76), (1,66,76), (1,114,76)])) (.leaf 1 [(1,6,8), (1,1,10),
    (1,5,12), (1,18,24), (1,20,24), (1,4,26), (1,6,28), (1,17,32), (1,19,38), (1,5,40), (1,37,40),
    (5,25,47), (1,22,49), (1,52,56), (4,59,64), (1,50,65), (1,49,68), (1,50,68), (2,3,72),
    (5,25,79), (5,42,79), (1,70,80), (1,78,86), (1,66,88), (1,1,104), (1,69,108), (2,16,110),
    (6,31,110)] [(33,0,7), (2,8,7), (1,9,7), (1,16,7), (1,32,7), (1,65,7), (1,80,7), (1,81,7),
    (2,96,7), (1,112,7), (1,113,7), (1,114,7), (10,0,25), (2,2,25), (1,4,25), (10,7,25),
    (1,21,25), (1,32,25), (3,36,25), (7,42,25), (1,65,25), (1,66,25), (3,76,25), (2,82,25),
    (2,96,25), (2,100,25), (1,116,25), (12,0,42), (2,4,42), (9,7,42), (1,16,42), (2,20,42),
    (1,33,42), (1,35,42), (1,52,42), (1,64,42), (1,67,42), (11,76,42), (2,80,42), (2,84,42),
    (2,97,42), (14,0,76), (2,1,76), (2,2,76), (14,7,76), (1,16,76), (2,18,76), (2,32,76),
    (2,33,76), (1,49,76), (1,66,76), (2,112,76)]))

lemma conf6_ok : conf6.ok 7 = true := by decide +kernel

def conf7 : Conf where
  G := [7,25,42,84]
  ws := [2,2,2,2,2,1,1]
  al := 1
  be := 6
  c :=
  (.split 0 (.split 1 (.split 7 (.leaf 1 [] [(4,2,7), (2,3,7), (4,4,7), (2,5,7), (2,6,7), (4,8,7),
    (1,12,7), (2,16,7), (2,24,7), (2,25,7), (1,33,7), (3,40,7), (1,44,7), (2,48,7), (1,49,7),
    (1,52,7), (1,56,7), (2,59,7), (1,64,7), (3,72,7), (3,80,7), (3,89,7), (2,93,7), (2,96,7),
    (2,106,7), (1,107,7), (2,112,7), (1,126,7), (2,16,25), (2,18,25), (2,20,25), (1,32,25),
    (1,34,25), (1,35,25), (3,36,25), (1,38,25), (1,47,25), (1,50,25), (4,64,25), (1,66,25),
    (1,67,25), (3,68,25), (1,82,25), (1,84,25), (2,96,25), (2,98,25), (2,100,25), (1,107,25),
    (2,9,42), (1,12,42), (2,17,42), (1,37,42), (1,48,42), (2,65,42), (2,66,42), (1,69,42),
    (2,76,42), (1,81,42), (3,95,42), (2,97,42), (4,116,42), (2,10,84), (3,15,84), (4,32,84),
    (2,33,84), (2,34,84), (1,41,84), (1,42,84), (1,43,84), (1,47,84), (1,55,84), (1,65,84),
    (1,70,84), (1,73,84), (1,74,84), (1,88,84), (2,104,84)]) (.leaf 1 [(1,12,18), (1,6,24),
    (1,17,36), (1,33,44), (1,3,49), (1,6,50), (1,4,56), (3,47,64), (1,47,66), (1,41,68), (1,8,70),
    (1,5,72), (1,2,73), (1,35,80), (1,2,81), (2,32,87), (1,66,88), (1,18,97), (1,9,100)] [(2,8,7),
    (2,16,7), (1,32,7), (3,48,7), (1,65,7), (2,72,7), (1,76,7), (2,96,7), (2,112,7), (1,2,25),
    (1,3,25), (2,4,25), (14,7,25), (1,12,25), (1,32,25), (2,34,25), (2,36,25), (1,37,25),
    (2,64,25), (1,66,25), (1,67,25), (1,69,25), (1,82,25), (1,84,25), (2,96,25), (1,97,25),
    (2,98,25), (1,100,25), (3,124,25), (1,4,42), (7,7,42), (1,9,42), (1,17,42), (2,20,42),
    (1,24,42), (5,31,42), (1,32,42), (1,52,42), (2,65,42), (2,68,42), (2,80,42), (2,84,42),
    (6,87,42), (1,89,42), (1,121,42), (1,2,84), (1,5,84), (11,7,84), (1,8,84), (2,10,84),
    (2,16,84), (1,29,84), (5,31,84), (2,33,84), (1,34,84), (1,38,84), (3,40,84), (2,42,84),
    (1,74,84), (2,104,84)])) (.leaf 1 [(1,2,8), (1,12,18), (1,5,24), (1,6,24), (1,17,35),
    (1,17,36), (1,5,40), (5,25,47), (1,4,56), (1,42,64), (2,43,64), (1,47,64), (1,59,64),
    (1,10,65), (1,59,65), (1,12,66), (1,59,67), (1,3,68), (1,9,68), (1,50,68), (1,33,69),
    (1,36,73), (1,3,80), (1,34,81), (1,34,85), (5,25,87), (2,33,87), (1,2,88), (4,32,93),
    (2,87,96), (1,49,98), (1,9,101), (1,41,122)] [(24,1,7), (2,8,7), (2,16,7), (1,34,7), (3,48,7),
    (3,72,7), (2,100,7), (2,104,7), (1,106,7), (10,1,25), (2,2,25), (1,4,25), (4,7,25), (1,32,25),
    (1,36,25), (1,37,25), (6,43,25), (1,44,25), (1,65,25), (2,66,25), (1,82,25), (7,85,25),
    (2,96,25), (9,1,42), (9,7,42), (1,16,42), (2,20,42), (1,38,42), (1,52,42), (1,70,42),
    (1,76,42), (1,80,42), (4,84,42), (6,85,42), (2,112,42), (14,1,84), (1,4,84), (1,6,84),
    (11,7,84), (1,8,84), (2,10,84), (1,16,84), (2,40,84), (1,74,84), (1,80,84), (2,97,84),
    (1,98,84)])) (.leaf 4 [(8,6,16), (2,5,18), (6,12,18), (1,9,20), (2,8,22), (4,1,38), (2,17,40),
    (4,4,41), (1,16,46), (20,25,47), (4,37,49), (4,1,50), (4,2,52), (4,4,56), (16,47,64),
    (4,24,65), (4,44,65), (4,59,65), (2,12,66), (4,24,66), (4,59,66), (1,8,67), (3,16,67),
    (4,9,68), (8,10,68), (1,40,69), (4,8,70), (3,3,72), (1,59,73), (2,33,76), (2,66,76), (1,1,80),
    (1,3,80), (1,40,80), (4,34,81), (20,25,87), (11,32,87), (24,42,87), (4,3,88), (9,32,93),
    (7,93,96), (1,81,98), (1,69,104), (3,35,112)] [(131,0,7), (5,8,7), (3,9,7), (6,17,7),
    (12,48,7), (4,64,7), (9,72,7), (3,73,7), (8,96,7), (5,112,7), (40,0,25), (8,2,25), (3,4,25),
    (2,5,25), (16,7,25), (3,20,25), (2,33,25), (12,36,25), (21,42,25), (4,74,25), (4,82,25),
    (28,84,25), (1,96,25), (7,98,25), (7,104,25), (41,0,42), (3,1,42), (5,4,42), (48,7,42),
    (4,16,42), (5,20,42), (6,22,42), (1,35,42), (8,80,42), (16,84,42), (8,97,42), (8,100,42),
    (40,0,84), (4,2,84), (4,5,84), (67,7,84), (4,8,84), (8,33,84), (8,34,84), (8,40,84),
    (12,78,84)]))

lemma conf7_ok : conf7.ok 7 = true := by decide +kernel

def confs : List Conf := [conf0, conf1, conf2, conf3, conf4, conf5, conf6, conf7]

lemma confs_ok : ∀ t ∈ confs, t.ok 7 = true := by
  simp only [confs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨conf0_ok, conf1_ok, conf2_ok, conf3_ok, conf4_ok, conf5_ok, conf6_ok, conf7_ok⟩

/-- Sorted column list, index of its configuration, and a permutation carrying one to the other. -/
def table : List (List ℕ × ℕ × List ℕ) := [
  ([1, 2, 3, 4, 8, 12, 15], 0, [6, 2, 0, 1, 5, 3, 4]),
  ([1, 2, 3, 4, 8, 13, 14], 1, [5, 6, 3, 4, 2, 0, 1]),
  ([1, 2, 3, 4, 9, 12, 14], 2, [6, 5, 4, 3, 2, 1, 0]),
  ([1, 2, 3, 4, 10, 12, 13], 2, [6, 5, 4, 3, 2, 0, 1]),
  ([1, 2, 3, 4, 11, 12, 12], 3, [4, 2, 0, 1, 5, 6, 3]),
  ([1, 2, 3, 5, 8, 12, 14], 2, [6, 5, 3, 4, 2, 1, 0]),
  ([1, 2, 3, 5, 10, 12, 12], 4, [5, 6, 3, 4, 2, 0, 1]),
  ([1, 2, 3, 6, 8, 12, 13], 2, [6, 5, 3, 4, 2, 0, 1]),
  ([1, 2, 3, 6, 9, 12, 12], 4, [5, 6, 3, 4, 2, 1, 0]),
  ([1, 2, 3, 7, 8, 12, 12], 3, [3, 2, 0, 1, 5, 6, 4]),
  ([1, 2, 4, 5, 8, 10, 15], 0, [6, 3, 0, 2, 5, 1, 4]),
  ([1, 2, 4, 5, 8, 11, 14], 1, [5, 6, 1, 4, 3, 0, 2]),
  ([1, 2, 4, 5, 9, 10, 14], 2, [6, 5, 4, 1, 3, 2, 0]),
  ([1, 2, 4, 5, 10, 10, 13], 3, [6, 3, 0, 2, 4, 5, 1]),
  ([1, 2, 4, 5, 10, 11, 12], 2, [5, 4, 6, 1, 3, 0, 2]),
  ([1, 2, 4, 6, 8, 9, 15], 0, [6, 3, 1, 2, 5, 0, 4]),
  ([1, 2, 4, 6, 8, 11, 13], 1, [5, 6, 0, 4, 3, 1, 2]),
  ([1, 2, 4, 6, 9, 9, 14], 3, [6, 3, 1, 2, 4, 5, 0]),
  ([1, 2, 4, 6, 9, 10, 13], 2, [6, 4, 5, 0, 3, 2, 1]),
  ([1, 2, 4, 6, 9, 11, 12], 2, [5, 4, 6, 0, 3, 1, 2]),
  ([1, 2, 4, 7, 8, 9, 14], 1, [3, 6, 1, 2, 5, 0, 4]),
  ([1, 2, 4, 7, 8, 10, 13], 1, [3, 6, 0, 2, 5, 1, 4]),
  ([1, 2, 4, 7, 8, 11, 12], 1, [3, 5, 0, 1, 6, 2, 4]),
  ([1, 2, 4, 7, 9, 10, 12], 6, [4, 5, 6, 3, 0, 1, 2]),
  ([1, 2, 5, 5, 8, 10, 14], 3, [6, 5, 1, 4, 2, 3, 0]),
  ([1, 2, 5, 5, 10, 10, 12], 5, [2, 3, 6, 0, 4, 5, 1]),
  ([1, 2, 5, 6, 8, 9, 14], 2, [6, 3, 2, 1, 5, 4, 0]),
  ([1, 2, 5, 6, 8, 10, 13], 2, [6, 2, 3, 0, 5, 4, 1]),
  ([1, 2, 5, 6, 8, 11, 12], 6, [2, 3, 6, 5, 0, 1, 4]),
  ([1, 2, 5, 6, 9, 10, 12], 7, [6, 2, 3, 4, 5, 0, 1]),
  ([1, 2, 5, 7, 8, 10, 12], 2, [3, 2, 6, 0, 5, 1, 4]),
  ([1, 2, 6, 6, 8, 9, 13], 3, [6, 5, 0, 4, 2, 3, 1]),
  ([1, 2, 6, 6, 9, 9, 12], 5, [2, 3, 6, 1, 4, 5, 0]),
  ([1, 2, 6, 7, 8, 9, 12], 2, [3, 2, 6, 1, 5, 0, 4]),
  ([1, 3, 3, 4, 8, 12, 14], 3, [6, 5, 3, 4, 1, 2, 0]),
  ([1, 3, 3, 4, 10, 12, 12], 5, [1, 2, 4, 0, 5, 6, 3]),
  ([1, 3, 3, 6, 8, 12, 12], 5, [1, 2, 3, 0, 5, 6, 4]),
  ([1, 3, 4, 5, 8, 10, 14], 2, [6, 5, 1, 4, 3, 2, 0]),
  ([1, 3, 4, 5, 10, 10, 12], 4, [4, 5, 1, 6, 3, 0, 2]),
  ([1, 3, 4, 6, 8, 9, 14], 2, [6, 3, 1, 2, 5, 4, 0]),
  ([1, 3, 4, 6, 8, 10, 13], 6, [1, 3, 5, 6, 0, 2, 4]),
  ([1, 3, 4, 6, 8, 11, 12], 2, [5, 1, 3, 0, 6, 4, 2]),
  ([1, 3, 4, 6, 9, 10, 12], 7, [5, 1, 3, 4, 6, 0, 2]),
  ([1, 3, 4, 7, 8, 10, 12], 2, [3, 1, 5, 0, 6, 2, 4]),
  ([1, 3, 5, 6, 8, 10, 12], 7, [3, 1, 5, 2, 6, 0, 4]),
  ([1, 3, 6, 6, 8, 9, 12], 4, [2, 3, 1, 6, 5, 0, 4]),
  ([1, 4, 5, 6, 8, 10, 11], 2, [6, 5, 3, 4, 2, 0, 1]),
  ([1, 4, 5, 6, 9, 10, 10], 4, [5, 6, 3, 4, 2, 1, 0]),
  ([1, 4, 5, 7, 8, 10, 10], 3, [3, 2, 0, 1, 5, 6, 4]),
  ([1, 4, 6, 6, 8, 9, 11], 3, [6, 5, 0, 4, 2, 3, 1]),
  ([1, 4, 6, 6, 9, 9, 10], 5, [2, 3, 6, 1, 4, 5, 0]),
  ([1, 4, 6, 7, 8, 9, 10], 2, [3, 2, 6, 1, 5, 0, 4]),
  ([1, 5, 5, 6, 8, 10, 10], 5, [1, 2, 3, 0, 5, 6, 4]),
  ([1, 5, 6, 6, 8, 9, 10], 4, [2, 3, 1, 6, 5, 0, 4]),
  ([2, 3, 3, 4, 8, 12, 13], 3, [6, 5, 3, 4, 1, 2, 0]),
  ([2, 3, 3, 4, 9, 12, 12], 5, [1, 2, 4, 0, 5, 6, 3]),
  ([2, 3, 3, 5, 8, 12, 12], 5, [1, 2, 3, 0, 5, 6, 4]),
  ([2, 3, 4, 5, 8, 9, 14], 6, [1, 3, 5, 6, 0, 2, 4]),
  ([2, 3, 4, 5, 8, 10, 13], 2, [6, 3, 1, 2, 5, 4, 0]),
  ([2, 3, 4, 5, 8, 11, 12], 2, [5, 1, 3, 0, 6, 4, 2]),
  ([2, 3, 4, 5, 9, 10, 12], 7, [4, 1, 3, 5, 6, 0, 2]),
  ([2, 3, 4, 6, 8, 9, 13], 2, [6, 5, 1, 4, 3, 2, 0]),
  ([2, 3, 4, 6, 9, 9, 12], 4, [4, 5, 1, 6, 3, 0, 2]),
  ([2, 3, 4, 7, 8, 9, 12], 2, [3, 1, 5, 0, 6, 2, 4]),
  ([2, 3, 5, 5, 8, 10, 12], 4, [2, 3, 1, 6, 5, 0, 4]),
  ([2, 3, 5, 6, 8, 9, 12], 7, [2, 1, 5, 3, 6, 0, 4]),
  ([2, 4, 5, 5, 8, 10, 11], 3, [6, 5, 0, 4, 2, 3, 1]),
  ([2, 4, 5, 5, 9, 10, 10], 5, [2, 3, 4, 1, 5, 6, 0]),
  ([2, 4, 5, 6, 8, 9, 11], 2, [6, 5, 2, 4, 3, 0, 1]),
  ([2, 4, 5, 6, 9, 9, 10], 4, [4, 5, 2, 6, 3, 1, 0]),
  ([2, 4, 5, 7, 8, 9, 10], 2, [3, 2, 5, 1, 6, 0, 4]),
  ([2, 4, 6, 7, 8, 9, 9], 3, [3, 2, 0, 1, 5, 6, 4]),
  ([2, 5, 5, 6, 8, 9, 10], 4, [1, 2, 3, 5, 6, 0, 4]),
  ([2, 5, 6, 6, 8, 9, 9], 5, [2, 3, 1, 0, 5, 6, 4]),
  ([3, 3, 4, 5, 8, 10, 12], 4, [0, 1, 3, 5, 6, 2, 4]),
  ([3, 3, 4, 6, 8, 9, 12], 4, [0, 1, 3, 5, 6, 2, 4]),
  ([3, 4, 5, 5, 8, 10, 10], 5, [2, 3, 0, 1, 5, 6, 4]),
  ([3, 4, 5, 6, 8, 9, 10], 7, [0, 2, 5, 3, 6, 1, 4]),
  ([3, 4, 6, 6, 8, 9, 9], 5, [2, 3, 0, 1, 5, 6, 4])]

theorem prove : 
    (∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C D : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    6 ≤ (A ∪ B ∪ C).card → 6 ≤ (A ∪ B ∪ D).card →
    6 ≤ (A ∪ C ∪ D).card → 6 ≤ (B ∪ C ∪ D).card →
    (A ∪ B ∪ C ∪ D).card = 7 →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card) := by
  classical
  intro m F A B C D huc hA hB hC hD cA cB cC cD nAB nAC nAD nBC nBD nCD h1 h2 h3 h4 hu
  have two {X Y : Finset (Fin m)} (cX : X.card = 3) (cY : Y.card = 3) (h : X ≠ Y) :
      4 ≤ (X ∪ Y).card := by
    by_contra! hlt
    have h1 : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : Y = X ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
    exact h (h1.trans h2.symm)
  apply four A B C D F huc hA hB hC hD cA cB cC cD hu table confs [(3, 4), (5, 4), (9, 4), (6, 4), (10, 4), (12, 4), (7, 6), (11, 6), (13, 6), (14, 6), (15, 7)] ?_ confs_ok (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨sel_ge _ _ _ _ 3 4 ?_ (by decide), sel_ge _ _ _ _ 5 4 ?_ (by decide),
    sel_ge _ _ _ _ 9 4 ?_ (by decide), sel_ge _ _ _ _ 6 4 ?_ (by decide),
    sel_ge _ _ _ _ 10 4 ?_ (by decide), sel_ge _ _ _ _ 12 4 ?_ (by decide),
    sel_ge _ _ _ _ 7 6 ?_ (by decide), sel_ge _ _ _ _ 11 6 ?_ (by decide),
    sel_ge _ _ _ _ 13 6 ?_ (by decide), sel_ge _ _ _ _ 14 6 ?_ (by decide),
    sel_ge _ _ _ _ 15 7 ?_ (by decide)⟩
  · simpa [Nat.testBit] using two cA cB nAB
  · simpa [Nat.testBit] using two cA cC nAC
  · simpa [Nat.testBit] using two cA cD nAD
  · simpa [Nat.testBit] using two cB cC nBC
  · simpa [Nat.testBit] using two cB cD nBD
  · simpa [Nat.testBit] using two cC cD nCD
  · simpa [Nat.testBit] using h1
  · simpa [Nat.testBit] using h2
  · simpa [Nat.testBit] using h3
  · simpa [Nat.testBit] using h4
  · simpa [Nat.testBit] using hu.ge

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2b

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  ⟨OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2a.prove_h1, OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2b.prove⟩
