import Mathlib

open Finset

def pm187BadRow (U : Finset ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter (fun W => 4*W.card < U.card ∨ 4*(U.card-W.card) < U.card)

/-- Encode a failed row balance condition as a finite family of exact forbidden
binary patterns. Each row contributes once per forbidden subset of its labels. -/
theorem pm187Outer (rows : Finset (Finset ℕ)) (hne : ∀ U ∈ rows, U.Nonempty)
    (hs : ∀ v : ℕ, ∑ U ∈ rows.filter (fun U => v ∈ U),
      ((pm187BadRow U).card : ℝ) * ((17:ℝ)/32)^U.card ≤ 1/32) :
    let Sparse := fun E : Finset (Finset ℕ × Finset ℕ) =>
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
      ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2
    let Avoid := fun (E : Finset (Finset ℕ × Finset ℕ)) (C : Finset ℕ) =>
      ∀ i ∈ E, C ∩ i.1 ≠ i.2
    ∃ E : Finset (Finset ℕ × Finset ℕ), Sparse E ∧
      ∀ C : Finset ℕ, Avoid E C → ∀ U ∈ rows,
        U.card ≤ 4*(C ∩ U).card ∧ U.card ≤ 4*(U.card - (C ∩ U).card) := by
  dsimp only
  let F := fun U : Finset ℕ => ({U} : Finset (Finset ℕ)) ×ˢ pm187BadRow U
  have memF (z : Finset ℕ × Finset ℕ) (U : Finset ℕ) :
      z ∈ F U ↔ z.1 = U ∧ z.2 ∈ pm187BadRow U := by
    simp only [F, mem_product, mem_singleton]
  refine ⟨rows.biUnion F, ⟨1/16, by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨U, hU, hzU⟩ := mem_biUnion.mp hz
    rw [((memF z U).mp hzU).1]
    exact hne U hU
  · intro v
    let R := rows.filter (fun U => v ∈ U)
    have hfilter : (rows.biUnion F).filter (fun i => v ∈ i.1) = R.biUnion F := by
      ext z
      constructor
      · intro h
        obtain ⟨hz, hv⟩ := mem_filter.mp h
        obtain ⟨U, hU, hzU⟩ := mem_biUnion.mp hz
        rw [((memF z U).mp hzU).1] at hv
        exact mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨hU, hv⟩, hzU⟩
      · intro h
        obtain ⟨U, hU, hzU⟩ := mem_biUnion.mp h
        obtain ⟨hUR, hv⟩ := mem_filter.mp hU
        rw [← ((memF z U).mp hzU).1] at hv
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨U, hUR, hzU⟩, hv⟩
    have hdis : (R : Set (Finset ℕ)).PairwiseDisjoint F := by
      intro U _ V _ hneUV
      apply disjoint_left.mpr
      intro z hU hV
      exact hneUV (((memF z U).mp hU).1.symm.trans ((memF z V).mp hV).1)
    rw [hfilter, sum_biUnion hdis, show ((1+(1/16:ℝ))/2) = 17/32 by norm_num,
      show ((1/16:ℝ)/2) = 1/32 by norm_num]
    refine le_trans (le_of_eq ?_) (hs v)
    refine sum_congr rfl ?_
    intro U _
    simp [F]
  · intro C havoid U hU
    have hgood : C ∩ U ∉ pm187BadRow U := by
      intro hbad
      apply havoid (U, C ∩ U) _ rfl
      exact mem_biUnion.mpr ⟨U, hU, (memF _ _).mpr ⟨rfl, hbad⟩⟩
    have hmem : C ∩ U ∈ U.powerset := mem_powerset.mpr inter_subset_right
    simp only [pm187BadRow, mem_filter, hmem, true_and, not_or, not_lt] at hgood
    exact hgood

/-- A short tail of the binomial distribution can be bounded using a
single geometric weight. -/
theorem pm187RowMono {n r : ℕ} {C : ℝ} (hC : 1 ≤ C) (h4 : 3 ≤ C ^ 4)
    (h : 4*r < n) : 1 ≤ C^n * (1/3:ℝ)^r := by
  have hp : (3:ℝ)^r ≤ C^n := by
    calc
      _ ≤ (C^4)^r := pow_le_pow_left₀ (by norm_num) h4 r
      _ = C^(4*r) := (pow_mul C 4 r).symm
      _ ≤ C^n := pow_le_pow_right₀ hC h.le
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  exact (one_le_div (by positivity)).mpr hp

def pm187Unbalanced (U : Finset ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter fun W => 4*W.card < U.card ∨ 4*(U.card-W.card) < U.card

theorem pm187RowAux (U : Finset ℕ) (C : ℝ) (hC : 1 ≤ C) (h4 : 3 ≤ C^4) :
    ((pm187Unbalanced U).card : ℝ) * ((17:ℝ)/32)^U.card ≤
      2 * ((17/24:ℝ)*C)^U.card := by
  have hC' : 0 ≤ C := by linarith
  let f : Finset ℕ → ℝ := fun W => (1/3:ℝ)^W.card + (1/3:ℝ)^(U.card-W.card)
  have hf (W : Finset ℕ) : 0 ≤ f W := by unfold f; positivity
  have hone (W : Finset ℕ) (hW : W ∈ pm187Unbalanced U) : 1 ≤ C^U.card * f W := by
    unfold f
    rw [mul_add]
    rcases (Finset.mem_filter.mp hW).2 with h | h
    · exact (pm187RowMono hC h4 h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pm187RowMono hC h4 h).trans (le_add_of_nonneg_left (by positivity))
  have hsmall : ∑ W ∈ U.powerset, (1/3:ℝ)^W.card = (4/3:ℝ)^U.card := by
    simpa only [Finset.prod_const, show (1:ℝ)+1/3=4/3 by norm_num] using
      (Finset.prod_one_add (f := fun _ : ℕ => (1/3:ℝ)) U).symm
  have hlarge : ∑ W ∈ U.powerset, (1/3:ℝ)^(U.card-W.card) = (4/3:ℝ)^U.card := by
    have hp := (Finset.prod_add (fun _ : ℕ => (1:ℝ)) (fun _ => (1/3:ℝ)) U).symm
    simp only [Finset.prod_const, one_pow, one_mul, show (1:ℝ)+1/3=4/3 by norm_num] at hp
    refine Eq.trans ?_ hp
    apply Finset.sum_congr rfl
    intro W hW
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hW)]
  have hcount : ((pm187Unbalanced U).card : ℝ) ≤ C^U.card * (2 * (4/3:ℝ)^U.card) := by
    calc
      _ = ∑ _W ∈ pm187Unbalanced U, (1:ℝ) := by simp
      _ ≤ ∑ W ∈ pm187Unbalanced U, C^U.card * f W := Finset.sum_le_sum hone
      _ ≤ ∑ W ∈ U.powerset, C^U.card * f W := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        exact fun W _ _ => mul_nonneg (pow_nonneg hC' _) (hf W)
      _ = _ := by
        rw [← Finset.mul_sum]
        unfold f
        rw [Finset.sum_add_distrib,hsmall,hlarge,two_mul]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (17/32:ℝ)^U.card)).trans_eq ?_
  rw [show (17/24:ℝ) = (4/3)*(17/32) by norm_num, mul_pow, mul_pow]
  ring

theorem pm187CoverRow (U : Finset ℕ) :
    let bad := U.powerset.filter fun W => 4*W.card < U.card ∨ 4*(U.card-W.card) < U.card
    (bad.card : ℝ) * (17/32:ℝ)^U.card ≤
      2 * ((17/24:ℝ) * Real.rpow 3 (1/4:ℝ))^U.card := by
  have h4 : (Real.rpow 3 (1/4:ℝ)) ^ 4 = 3 := by
    change ((3:ℝ) ^ (1/4:ℝ)) ^ 4 = 3
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (x := 3) (n := 4) (by norm_num) (by decide))
  exact pm187RowAux U _ (Real.one_le_rpow (by norm_num) (by norm_num)) h4.ge

theorem pm187CoverRowRat (U : Finset ℕ) :
    ((pm187Unbalanced U).card : ℝ) * (17/32:ℝ)^U.card ≤ 2 * (17/18:ℝ)^U.card := by
  have h := pm187RowAux U (4/3) (by norm_num) (by norm_num)
  rwa [show (17/24:ℝ)*(4/3)=17/18 by norm_num] at h

theorem pm187CoverRowDyadic (U : Finset ℕ) (q : ℕ) (hq : 16*q ≤ U.card) :
    ((pm187Unbalanced U).card : ℝ) * (17/32:ℝ)^U.card ≤ 2 * (1/2:ℝ)^q := by
  refine (pm187CoverRowRat U).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    (17/18:ℝ)^U.card ≤ (17/18:ℝ)^(16*q) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
    _ = ((17/18:ℝ)^16)^q := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) q

theorem pm187Balanced (rows : Finset (Finset ℕ)) (hne : ∀ U ∈ rows, U.Nonempty)
    (hs : ∀ v : ℕ, ∑ U ∈ rows.filter (fun U => v ∈ U),
      2 * (17/18 : ℝ)^U.card ≤ 1/32) :
    ∃ E : Finset (Finset ℕ × Finset ℕ),
      (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
        ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2) ∧
      ∀ C : Finset ℕ, (∀ i ∈ E, C ∩ i.1 ≠ i.2) → ∀ U ∈ rows,
        U.card ≤ 4*(C ∩ U).card ∧ U.card ≤ 4*(U.card - (C ∩ U).card) :=
  pm187Outer rows hne (fun v => (Finset.sum_le_sum
    (fun U _ => pm187CoverRowRat U)).trans (hs v))

theorem pm187Rows : (
  ∀ rows : Finset (Finset ℕ), (∀ U ∈ rows, U.Nonempty) →
    (∀ v : ℕ, ∑ U ∈ rows.filter (fun U => v ∈ U), 2 * (17/18 : ℝ)^U.card ≤ 1/32) →
    ∃ E : Finset (Finset ℕ × Finset ℕ),
      (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
        ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2) ∧
      ∀ C : Finset ℕ, (∀ i ∈ E, C ∩ i.1 ≠ i.2) → ∀ U ∈ rows,
        U.card ≤ 4*(C ∩ U).card ∧ U.card ≤ 4*(U.card - (C ∩ U).card)
) := by
  exact pm187Balanced

theorem main_result : ∀ rows : Finset (Finset ℕ), (∀ U ∈ rows, U.Nonempty) →
  (∀ v : ℕ, ∑ U ∈ rows.filter (fun U => v ∈ U), 2 * (17/18 : ℝ)^U.card ≤ 1/32) →
  ∃ E : Finset (Finset ℕ × Finset ℕ),
    (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ i ∈ E, i.1.Nonempty) ∧
      ∀ v : ℕ, ∑ i ∈ E.filter (fun i => v ∈ i.1), ((1+ε)/2)^i.1.card ≤ ε / 2) ∧
    ∀ C : Finset ℕ, (∀ i ∈ E, C ∩ i.1 ≠ i.2) → ∀ U ∈ rows,
      U.card ≤ 4*(C ∩ U).card ∧ U.card ≤ 4*(U.card - (C ∩ U).card) :=
by
  exact pm187Rows

#print axioms main_result
