import OMAStatements.S_mo_272816
import Mathlib

namespace OMA.Aux272816

open OMA.S_mo_272816

def ipZ (w w' : Fin 8 → ℤ) : ℤ :=
  w 0 * w' 0 + w 1 * w' 1 + w 2 * w' 2 + w 3 * w' 3 + w 4 * w' 4 + w 5 * w' 5 + w 6 * w' 6 +
    w 7 * w' 7

def sZ (w : Fin 8 → ℤ) : ℤ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7

def cv (w : Fin 8 → ℤ) : Fin 8 → ℝ := fun i => (w i : ℝ)

open Classical in
noncomputable def ind (S : Set (Fin 8 → ℝ)) (u : Fin 8 → ℝ) : ℤ := if u ∈ S ∨ -u ∈ S then 1 else 0

theorem ip_cv (w w' : Fin 8 → ℤ) : ip (cv w) (cv w') = (ipZ w w' : ℝ) := by
  simp [ip, cv, ipZ, Fin.sum_univ_eight]

theorem mem_cv (w : Fin 8 → ℤ) (h : sZ w % 2 = 0) : cv w ∈ E8 := by
  obtain ⟨k, hk⟩ : ∃ k, sZ w = 2 * k := ⟨sZ w / 2, by omega⟩
  refine ⟨Or.inl (fun i => ⟨w i, rfl⟩), k, ?_⟩
  have : (∑ i, cv w i) = (sZ w : ℝ) := by simp [cv, sZ, Fin.sum_univ_eight]
  rw [this, hk]; push_cast; ring

theorem frame_count (S : Set (Fin 8 → ℝ)) (v : Fin 8 → Fin 8 → ℝ)
    (hv : ∀ i, nrm (v i) = 4) (ho : ∀ i j, i ≠ j → ip (v i) (v j) = 0)
    (h : ∃! w, w ∈ {w | ∃ i, w = v i ∨ w = -v i} ∧ w ∈ S) :
    (∑ i, ind S (v i)) = 1 := by
  obtain ⟨w, ⟨⟨i, hi⟩, hwS⟩, huniq⟩ := h
  have ipneg : ∀ x y : Fin 8 → ℝ, ip (-x) y = - ip x y := by
    intro x y; simp [ip, Finset.sum_neg_distrib]
  have key : ∀ j, (v j ∈ S ∨ -v j ∈ S) → j = i := by
    intro j hj
    by_contra hne
    have h0 := ho j i hne
    have hn : nrm (v i) = 4 := hv i
    unfold nrm at hn
    rcases hj with hj | hj
    · have := huniq (v j) ⟨⟨j, Or.inl rfl⟩, hj⟩
      rcases hi with hi | hi
      · rw [this, hi] at h0; linarith
      · rw [this, hi, ipneg] at h0; linarith
    · have := huniq (-v j) ⟨⟨j, Or.inr rfl⟩, hj⟩
      have e : v j = -w := by rw [← this, neg_neg]
      rcases hi with hi | hi
      · rw [e, hi, ipneg] at h0; linarith
      · rw [e, hi, neg_neg] at h0; linarith
  have hB : v i ∈ S ∨ -v i ∈ S := by
    rcases hi with hi | hi
    · exact Or.inl (hi ▸ hwS)
    · exact Or.inr (hi ▸ hwS)
  rw [Finset.sum_eq_single i]
  · unfold ind; rw [if_pos hB]
  · intro j _ hj; unfold ind; rw [if_neg]; intro hh; exact hj (key j hh)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem frame8 (S : Set (Fin 8 → ℝ)) (hS : IsNiceChoice S)
    (w0 w1 w2 w3 w4 w5 w6 w7 : Fin 8 → ℤ)
    (hn : ∀ i, ipZ (![w0, w1, w2, w3, w4, w5, w6, w7] i) (![w0, w1, w2, w3, w4, w5, w6, w7] i) = 4)
    (ho : ∀ i j, i ≠ j →
      ipZ (![w0, w1, w2, w3, w4, w5, w6, w7] i) (![w0, w1, w2, w3, w4, w5, w6, w7] j) = 0)
    (hs : ∀ i, sZ (![w0, w1, w2, w3, w4, w5, w6, w7] i) % 2 = 0) :
    ind S (cv w0) + ind S (cv w1) + ind S (cv w2) + ind S (cv w3) + ind S (cv w4) +
      ind S (cv w5) + ind S (cv w6) + ind S (cv w7) = 1 := by
  set W : Fin 8 → Fin 8 → ℤ := ![w0, w1, w2, w3, w4, w5, w6, w7] with hW
  have hfr : IsFrame {w | ∃ i, w = cv (W i) ∨ w = -cv (W i)} :=
    ⟨fun i => cv (W i), fun i => ⟨mem_cv _ (hs i), by unfold nrm; rw [ip_cv, hn i]; norm_num⟩,
      fun i j hij => by rw [ip_cv, ho i j hij]; norm_num, rfl⟩
  have := frame_count S (fun i => cv (W i))
    (fun i => by unfold nrm; rw [ip_cv, hn i]; norm_num)
    (fun i j hij => by rw [ip_cv, ho i j hij]; norm_num) (hS.2.2.2.2.2 _ hfr)
  simpa [Fin.sum_univ_eight, hW] using this

def p0 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 2, 0]
def p1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 2, 0, 0]
def p2 : Fin 8 → ℤ := ![0, 0, 0, 0, 2, 0, 0, 0]
def p3 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, -1, 1, -1]
def p4 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, -1, 1, 1]
def p5 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 1, -1, -1]
def p6 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 1, -1, 1]
def p7 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 1, 1, -1]
def p8 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 1, 1, 1]
def p9 : Fin 8 → ℤ := ![0, 0, 0, 2, 0, 0, 0, 0]
def p10 : Fin 8 → ℤ := ![0, 0, 1, 0, -1, 1, 0, -1]
def p11 : Fin 8 → ℤ := ![0, 0, 1, 0, -1, 1, 0, 1]
def p12 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, -1, 1, -1]
def p13 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, -1, 1, 1]
def p14 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 1, -1, -1]
def p15 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 1, -1, 1]
def p16 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 1, 1, -1]
def p17 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 1, 1, 1]
def p18 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, -1, 0, -1]
def p19 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, -1, 0, 1]
def p20 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 0, -1, -1]
def p21 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 0, -1, 1]
def p22 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 0, 1, -1]
def p23 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 0, 1, 1]
def p24 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 1, 0, -1]
def p25 : Fin 8 → ℤ := ![0, 0, 1, 0, 1, 1, 0, 1]
def p26 : Fin 8 → ℤ := ![0, 0, 2, 0, 0, 0, 0, 0]
def p27 : Fin 8 → ℤ := ![0, 1, -1, 0, 0, 1, 1, 0]
def p28 : Fin 8 → ℤ := ![0, 1, -1, 0, 1, 0, 1, 0]
def p29 : Fin 8 → ℤ := ![0, 1, -1, 0, 1, 1, 0, 0]
def p30 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 0, -1, -1]
def p31 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 0, -1, 1]
def p32 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 0, 1, -1]
def p33 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 0, 1, 1]
def p34 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 1, -1, 0]
def p35 : Fin 8 → ℤ := ![0, 1, 0, 0, -1, 1, 1, 0]
def p36 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, -1, -1, -1]
def p37 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, -1, -1, 1]
def p38 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, -1, 1, -1]
def p39 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, -1, 1, 1]
def p40 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 1, -1, -1]
def p41 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 1, -1, 1]
def p42 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 1, 1, -1]
def p43 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 1, 1, 1]
def p44 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, -1, -1, 0]
def p45 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, -1, 1, 0]
def p46 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, -1, -1]
def p47 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, -1, 1]
def p48 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, 1, -1]
def p49 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 0, 1, 1]
def p50 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 1, -1, 0]
def p51 : Fin 8 → ℤ := ![0, 1, 0, 0, 1, 1, 1, 0]
def p52 : Fin 8 → ℤ := ![0, 1, 1, 0, -1, 0, 1, 0]
def p53 : Fin 8 → ℤ := ![0, 1, 1, 0, -1, 1, 0, 0]
def p54 : Fin 8 → ℤ := ![0, 1, 1, 0, 0, -1, 1, 0]
def p55 : Fin 8 → ℤ := ![0, 2, 0, 0, 0, 0, 0, 0]
def p56 : Fin 8 → ℤ := ![1, -1, 0, 0, 0, 0, -1, 1]
def p57 : Fin 8 → ℤ := ![1, -1, 0, 0, 0, 0, 1, -1]
def p58 : Fin 8 → ℤ := ![1, -1, 0, 0, 0, 1, 0, 1]
def p59 : Fin 8 → ℤ := ![1, -1, 0, 0, 0, 1, 1, 0]
def p60 : Fin 8 → ℤ := ![1, -1, 0, 0, 1, 0, 0, 1]
def p61 : Fin 8 → ℤ := ![1, -1, 0, 0, 1, 0, 1, 0]
def p62 : Fin 8 → ℤ := ![1, -1, 0, 0, 1, 1, 0, 0]
def p63 : Fin 8 → ℤ := ![1, 0, -1, 0, -1, 0, 0, 1]
def p64 : Fin 8 → ℤ := ![1, 0, -1, 0, 0, 1, 1, 0]
def p65 : Fin 8 → ℤ := ![1, 0, -1, 0, 1, 0, 0, -1]
def p66 : Fin 8 → ℤ := ![1, 0, -1, 0, 1, 0, 1, 0]
def p67 : Fin 8 → ℤ := ![1, 0, -1, 0, 1, 1, 0, 0]
def p68 : Fin 8 → ℤ := ![1, 0, 0, -1, -1, 0, 0, 1]
def p69 : Fin 8 → ℤ := ![1, 0, 0, -1, 1, 0, 0, -1]
def p70 : Fin 8 → ℤ := ![1, 0, 0, -1, 1, 0, 1, 0]
def p71 : Fin 8 → ℤ := ![1, 0, 0, -1, 1, 1, 0, 0]
def p72 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, -1, -1, 0]
def p73 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, -1, 0, -1]
def p74 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, -1, 0, 1]
def p75 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 0, -1, -1]
def p76 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 0, -1, 1]
def p77 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 0, 1, -1]
def p78 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 0, 1, 1]
def p79 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 1, 0, -1]
def p80 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 1, 0, 1]
def p81 : Fin 8 → ℤ := ![1, 0, 0, 0, -1, 1, 1, 0]
def p82 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, -1, -1]
def p83 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, -1, 1]
def p84 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, 1, -1]
def p85 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, 1, 1]
def p86 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, -1, -1]
def p87 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, -1, 1]
def p88 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, 1, -1]
def p89 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, -1, -1, 0]
def p90 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, -1, 0, -1]
def p91 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, -1, 0, 1]
def p92 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 0, -1, -1]
def p93 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 0, -1, 1]
def p94 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 0, 1, -1]
def p95 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 1, 0, -1]
def p96 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 1, 0, 1]
def p97 : Fin 8 → ℤ := ![1, 0, 0, 0, 1, 1, 1, 0]
def p98 : Fin 8 → ℤ := ![1, 0, 0, 1, -1, 0, 0, -1]
def p99 : Fin 8 → ℤ := ![1, 0, 0, 1, 1, -1, 0, 0]
def p100 : Fin 8 → ℤ := ![1, 0, 0, 1, 1, 0, -1, 0]
def p101 : Fin 8 → ℤ := ![1, 0, 0, 1, 1, 0, 0, 1]
def p102 : Fin 8 → ℤ := ![1, 0, 1, 0, -1, 0, 0, -1]
def p103 : Fin 8 → ℤ := ![1, 0, 1, 0, -1, 0, 1, 0]
def p104 : Fin 8 → ℤ := ![1, 0, 1, 0, -1, 1, 0, 0]
def p105 : Fin 8 → ℤ := ![1, 0, 1, 0, 0, -1, 1, 0]
def p106 : Fin 8 → ℤ := ![1, 0, 1, 0, 1, -1, 0, 0]
def p107 : Fin 8 → ℤ := ![1, 0, 1, 0, 1, 0, -1, 0]
def p108 : Fin 8 → ℤ := ![1, 0, 1, 0, 1, 0, 0, 1]
def p109 : Fin 8 → ℤ := ![1, 1, 0, 0, -1, 0, 0, 1]
def p110 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, -1, 0, 1]
def p111 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, 0, -1, -1]
def p112 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, 0, 1, 1]
def p113 : Fin 8 → ℤ := ![1, 1, 0, 0, 0, 1, -1, 0]
def p114 : Fin 8 → ℤ := ![1, 1, 0, 0, 1, -1, 0, 0]
def p115 : Fin 8 → ℤ := ![1, 1, 0, 0, 1, 0, -1, 0]
def p116 : Fin 8 → ℤ := ![2, 0, 0, 0, 0, 0, 0, 0]

end OMA.Aux272816

open OMA.Aux272816 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272816.main) := by
  rintro ⟨⟨S, hS⟩, -⟩
  have e0 := frame8 S hS p2 p9 p26 p55 p82 p85 p87 p88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 := frame8 S hS p1 p9 p26 p55 p75 p78 p93 p94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := frame8 S hS p1 p9 p26 p31 p32 p46 p49 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := frame8 S hS p1 p9 p26 p30 p33 p47 p48 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e4 := frame8 S hS p1 p2 p9 p26 p56 p57 p111 p112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e5 := frame8 S hS p0 p9 p26 p55 p74 p79 p90 p96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e6 := frame8 S hS p0 p9 p26 p55 p73 p80 p91 p95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e7 := frame8 S hS p0 p1 p26 p55 p68 p69 p98 p101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e8 := frame8 S hS p0 p1 p9 p55 p63 p65 p102 p108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e9 := frame8 S hS p9 p26 p45 p50 p60 p82 p88 p109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e10 := frame8 S hS p9 p26 p44 p51 p60 p84 p86 p109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e11 := frame8 S hS p9 p26 p41 p42 p62 p75 p78 p114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e12 := frame8 S hS p9 p26 p40 p43 p62 p76 p77 p114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e13 := frame8 S hS p9 p26 p39 p42 p61 p73 p80 p115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e14 := frame8 S hS p9 p26 p38 p43 p61 p74 p79 p115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e15 := frame8 S hS p9 p26 p35 p50 p58 p75 p94 p110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e16 := frame8 S hS p9 p26 p35 p45 p57 p74 p96 p111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e17 := frame8 S hS p9 p26 p34 p51 p58 p77 p92 p110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e18 := frame8 S hS p9 p26 p34 p44 p56 p73 p95 p112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e19 := frame8 S hS p9 p26 p33 p48 p59 p73 p91 p113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e20 := frame8 S hS p9 p26 p32 p49 p59 p74 p90 p113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e21 := frame8 S hS p9 p21 p22 p55 p67 p82 p85 p104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e22 := frame8 S hS p9 p21 p22 p29 p36 p39 p53 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e23 := frame8 S hS p9 p20 p23 p55 p67 p83 p84 p104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e24 := frame8 S hS p9 p20 p23 p29 p37 p38 p53 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e25 := frame8 S hS p9 p19 p24 p55 p66 p82 p87 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e26 := frame8 S hS p9 p19 p24 p28 p36 p41 p52 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e27 := frame8 S hS p9 p18 p25 p55 p66 p83 p86 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e28 := frame8 S hS p9 p18 p25 p28 p37 p40 p52 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e29 := frame8 S hS p9 p15 p16 p55 p67 p75 p78 p106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e30 := frame8 S hS p9 p14 p17 p55 p67 p76 p77 p106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e31 := frame8 S hS p9 p13 p16 p55 p66 p73 p80 p107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e32 := frame8 S hS p9 p13 p15 p55 p63 p89 p97 p102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e33 := frame8 S hS p9 p12 p17 p55 p66 p74 p79 p107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e34 := frame8 S hS p9 p12 p14 p55 p65 p72 p81 p108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e35 := frame8 S hS p9 p11 p24 p55 p64 p75 p93 p105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e36 := frame8 S hS p9 p11 p24 p27 p30 p47 p54 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e37 := frame8 S hS p9 p10 p25 p55 p64 p76 p92 p105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e38 := frame8 S hS p9 p10 p25 p27 p31 p46 p54 p116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e39 := frame8 S hS p6 p7 p26 p55 p71 p75 p78 p99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e40 := frame8 S hS p5 p8 p26 p55 p71 p76 p77 p99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e41 := frame8 S hS p4 p7 p26 p55 p70 p73 p80 p100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e42 := frame8 S hS p4 p6 p26 p55 p68 p89 p97 p98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e43 := frame8 S hS p3 p8 p26 p55 p70 p74 p79 p100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e44 := frame8 S hS p3 p5 p26 p55 p69 p72 p81 p101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 : (2 : ℤ) * (2 * ind S (cv p0) + 3 * ind S (cv p1) + 1 * ind S (cv p2) + 1 * ind S (cv p3) + 1 * ind S (cv p4) + 1 * ind S (cv p5) + 1 * ind S (cv p6) + 1 * ind S (cv p7) + 1 * ind S (cv p8) + 19 * ind S (cv p9) + 1 * ind S (cv p10) + 1 * ind S (cv p11) + 1 * ind S (cv p12) + 1 * ind S (cv p13) + 1 * ind S (cv p14) + 1 * ind S (cv p15) + 1 * ind S (cv p16) + 1 * ind S (cv p17) + 1 * ind S (cv p18) + 1 * ind S (cv p19) + 1 * ind S (cv p20) + 1 * ind S (cv p21) + 1 * ind S (cv p22) + 1 * ind S (cv p23) + 2 * ind S (cv p24) + 2 * ind S (cv p25) + 13 * ind S (cv p26) + 1 * ind S (cv p27) + 1 * ind S (cv p28) + 1 * ind S (cv p29) + 1 * ind S (cv p30) + 1 * ind S (cv p31) + 1 * ind S (cv p32) + 1 * ind S (cv p33) + 1 * ind S (cv p34) + 1 * ind S (cv p35) + 1 * ind S (cv p36) + 1 * ind S (cv p37) + 1 * ind S (cv p38) + 1 * ind S (cv p39) + 1 * ind S (cv p40) + 1 * ind S (cv p41) + 1 * ind S (cv p42) + 1 * ind S (cv p43) + 1 * ind S (cv p44) + 1 * ind S (cv p45) + 1 * ind S (cv p46) + 1 * ind S (cv p47) + 1 * ind S (cv p48) + 1 * ind S (cv p49) + 1 * ind S (cv p50) + 1 * ind S (cv p51) + 1 * ind S (cv p52) + 1 * ind S (cv p53) + 1 * ind S (cv p54) + 12 * ind S (cv p55) + 1 * ind S (cv p56) + 1 * ind S (cv p57) + 1 * ind S (cv p58) + 1 * ind S (cv p59) + 1 * ind S (cv p60) + 1 * ind S (cv p61) + 1 * ind S (cv p62) + 1 * ind S (cv p63) + 1 * ind S (cv p64) + 1 * ind S (cv p65) + 2 * ind S (cv p66) + 2 * ind S (cv p67) + 1 * ind S (cv p68) + 1 * ind S (cv p69) + 1 * ind S (cv p70) + 1 * ind S (cv p71) + 1 * ind S (cv p72) + 3 * ind S (cv p73) + 3 * ind S (cv p74) + 3 * ind S (cv p75) + 2 * ind S (cv p76) + 2 * ind S (cv p77) + 2 * ind S (cv p78) + 2 * ind S (cv p79) + 2 * ind S (cv p80) + 1 * ind S (cv p81) + 2 * ind S (cv p82) + 1 * ind S (cv p83) + 1 * ind S (cv p84) + 1 * ind S (cv p85) + 1 * ind S (cv p86) + 1 * ind S (cv p87) + 1 * ind S (cv p88) + 1 * ind S (cv p89) + 1 * ind S (cv p90) + 1 * ind S (cv p91) + 1 * ind S (cv p92) + 1 * ind S (cv p93) + 1 * ind S (cv p94) + 1 * ind S (cv p95) + 1 * ind S (cv p96) + 1 * ind S (cv p97) + 1 * ind S (cv p98) + 1 * ind S (cv p99) + 1 * ind S (cv p100) + 1 * ind S (cv p101) + 1 * ind S (cv p102) + 1 * ind S (cv p103) + 1 * ind S (cv p104) + 1 * ind S (cv p105) + 1 * ind S (cv p106) + 1 * ind S (cv p107) + 1 * ind S (cv p108) + 1 * ind S (cv p109) + 1 * ind S (cv p110) + 1 * ind S (cv p111) + 1 * ind S (cv p112) + 1 * ind S (cv p113) + 1 * ind S (cv p114) + 1 * ind S (cv p115) + 4 * ind S (cv p116)) = 45 := by
    linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 + e11 + e12 + e13 + e14 + e15 + e16 + e17 + e18 + e19 + e20 + e21 + e22 + e23 + e24 + e25 + e26 + e27 + e28 + e29 + e30 + e31 + e32 + e33 + e34 + e35 + e36 + e37 + e38 + e39 + e40 + e41 + e42 + e43 + e44
  have h3 : (2 : ℤ) ∣ 45 := ⟨_, h2.symm⟩
  norm_num at h3
