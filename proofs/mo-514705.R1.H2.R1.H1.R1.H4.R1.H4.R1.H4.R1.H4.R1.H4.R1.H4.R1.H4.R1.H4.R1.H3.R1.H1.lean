import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Six-point triple-intersection completeness (mo-514705...H3.R1.H1):
Any three distinct three-element members A, B, C in a union-closed family F
with (A union B union C).card <= 6 that pairwise intersect force an abundant
coordinate, certified by integer Farkas branch-and-bound certificates on Fin 4,
Fin 5, and Fin 6.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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

lemma prove_h1 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.prove_h1
