import Mathlib
import Conjectures.Cuts.Task7952ebc7a3d159eb220e9954
import Conjectures.Cuts.Taskdda5bdac590d63962e81a07e
import Conjectures.Goldbach.CubicFixedLinearDefect
import Conjectures.Cuts.Taskc54ac21ff37eacae844d0dfc

/-
Difference-set bound for L-goldbach-cut-98e77cf508c112c342549166.
Uses the mixed moment argument of Hughes and Wooley, Theorem 4.1,
and the difference set refinement from Goldbach discussion 6737.
The main counting and divisor lemmas are from Taskdda5bdac590d63962e81a07e.
-/

namespace GoldbachCubicDifferenceSupport

open Finset Taskdda5bdAux

def supportDifferences (B : Finset ℤ) : Finset ℤ :=
  (B ×ˢ B).image (fun p => p.1 - p.2)

/-- A set can acquire a square's worth of distinct differences by adding at most
twice its side length. All collisions on the original set remain available. -/
theorem exists_extension_with_many_differences {A : Finset ℕ} {M m : ℕ}
    (hA : A ⊆ Icc 1 M) (hm : 0 < m) (hmM : m ^ 2 ≤ M) :
    ∃ B : Finset ℕ, A ⊆ B ∧ B ⊆ Icc 1 M ∧ B.card ≤ A.card + 2 * m ∧
      m ^ 2 ≤ (supportDifferences (B.image (fun n : ℕ => (n : ℤ)))).card := by
  let U := Icc 1 m
  let V := U.image (fun j => j * m)
  let B := A ∪ (U ∪ V)
  have hmle : m ≤ M := by
    calc
      m ≤ m * m := by simpa using Nat.mul_le_mul_right m hm
      _ ≤ M := by simpa only [pow_two] using hmM
  have hU : U ⊆ Icc 1 M := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans hmle⟩
  have hV : V ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hj₁ hm,
      (Nat.mul_le_mul_right m hj₂).trans (by simpa only [pow_two] using hmM)⟩
  have hCard : U.card = m := by simp [U, Nat.card_Icc]
  refine ⟨B, subset_union_left, union_subset hA (union_subset hU hV), ?_, ?_⟩
  · calc
      _ ≤ A.card + (U ∪ V).card := card_union_le _ _
      _ ≤ A.card + (U.card + V.card) := Nat.add_le_add_left (card_union_le _ _) _
      _ ≤ _ := by
        have hvCard : V.card ≤ U.card := card_image_le
        omega
  · have hRange : (range (m ^ 2)).image (fun k : ℕ => (k : ℤ)) ⊆
        supportDifferences (B.image (fun n : ℕ => (n : ℤ))) := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
      have hk' : k < m * m := by simpa only [pow_two, mem_range] using hk
      have hq : k / m < m := (Nat.div_lt_iff_lt_mul hm).mpr hk'
      have hr : k % m < m := Nat.mod_lt k hm
      have hj : k / m + 1 ∈ U :=
        mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt hq⟩
      have ht : m - k % m ∈ U :=
        mem_Icc.mpr ⟨Nat.sub_pos_of_lt hr, Nat.sub_le _ _⟩
      have htop : (k / m + 1) * m ∈ B :=
        mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hj))
      have hbottom : m - k % m ∈ B := mem_union_right _ (mem_union_left _ ht)
      refine mem_image.mpr ⟨⟨(((k / m + 1) * m : ℕ) : ℤ),
        ((m - k % m : ℕ) : ℤ)⟩, mem_product.mpr
          ⟨mem_image_of_mem _ htop, mem_image_of_mem _ hbottom⟩, ?_⟩
      push_cast [Nat.le_of_lt hr, add_mul]
      have hdivision := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div k m)
      push_cast at hdivision
      nlinarith only [hdivision]
    simpa only [card_image_of_injective _ Nat.cast_injective, card_range] using
      card_le_card hRange

private theorem crossed_differences_mem_support (A : Finset ℕ)
    {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hz : z ∈ (Fintype.piFinset fun _ : Fin 4 => A) ×ˢ
      (Fintype.piFinset fun _ : Fin 4 => A)) :
    (z.1 0 : ℤ) - (z.2 0 : ℤ) ∈ supportDifferences (A.image (fun n : ℕ => (n : ℤ))) ∧
      (z.2 1 : ℤ) - (z.1 3 : ℤ) ∈ supportDifferences (A.image (fun n : ℕ => (n : ℤ))) := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hz
  have hA₁ := Fintype.mem_piFinset.mp h₁
  have hA₂ := Fintype.mem_piFinset.mp h₂
  have gap (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      (x : ℤ) - (y : ℤ) ∈ supportDifferences (A.image (fun n : ℕ => (n : ℤ))) :=
    mem_image.mpr ⟨((x : ℤ), (y : ℤ)), mem_product.mpr
      ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, rfl⟩
  exact ⟨gap _ _ (hA₁ 0) (hA₂ 0), gap _ _ (hA₂ 1) (hA₁ 3)⟩

private theorem eighth_le_selected_differences (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (B H : Finset ℤ) (T : ℕ)
    (hT1 : 1 ≤ T)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    let Q := (quads B).filter (fun q => gp q ∈ H)
    ((Q ×ˢ Q).filter (fun p => wt P p.1 = wt P p.2)).card ≤
      (7 * P.natDegree ^ 3 * T ^ 2) * H.card * B.card ^ 4 := by
  dsimp only
  let Q := (quads B).filter (fun q => gp q ∈ H)
  change ((Q ×ˢ Q).filter (fun p => wt P p.1 = wt P p.2)).card ≤ _
  set D := P.natDegree with hD
  have hcs := cauchy_count Q (wt P) gp H (fun t ht => (mem_filter.mp ht).2)
  have hEnergy : ((Q ×ˢ Q).filter
      (fun p => wt P p.1 = wt P p.2 ∧ gp p.1 = gp p.2)) ⊆ energy P B := by
    intro z hz
    obtain ⟨hz, hw, hg⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp hz
    exact (mem_energy P B).mpr ⟨⟨(mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩, hw, hg⟩
  have h4 := four_le P B T hP (by
    intro b hb d hd hne
    have := hT b hb b hb d hd b hb
    rw [show P.eval d + P.eval b - P.eval b - P.eval b = P.eval d - P.eval b by ring] at this
    exact this hne)
  have he := energy_le P B T hP hT
  rw [← hD] at h4 he
  have h4' : (four P B).card ≤ (2 * D ^ 2 * T) * B.card ^ 2 := by
    refine h4.trans (Nat.mul_le_mul_right _ ?_)
    have : D * T ≤ D ^ 2 * T := by
      apply Nat.mul_le_mul_right; nlinarith
    have : D ^ 2 ≤ D ^ 2 * T := Nat.le_mul_of_pos_right _ hT1
    nlinarith
  have he' : (energy P B).card ≤ (7 * D ^ 3 * T ^ 2) * B.card ^ 4 := by
    refine he.trans ?_
    calc
      _ ≤ (2 + D) * ((2 * D ^ 2 * T) * B.card ^ 2 * B.card ^ 2) + D * T ^ 2 * B.card ^ 4 := by
        gcongr
      _ = ((2 + D) * (2 * D ^ 2 * T) + D * T ^ 2) * B.card ^ 4 := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have t : T ≤ T ^ 2 := by nlinarith
        have k1 : (2 + D) * (2 * D ^ 2 * T) ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) := by gcongr
        have k2 : (2 + D) * (2 * D ^ 2) + D ≤ 7 * D ^ 3 := by nlinarith [sq_nonneg D]
        calc
          _ ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) + D * T ^ 2 := by omega
          _ = ((2 + D) * (2 * D ^ 2) + D) * T ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ k2
  calc
    _ ≤ _ := hcs
    _ ≤ H.card * (energy P B).card := Nat.mul_le_mul_left _ (card_le_card hEnergy)
    _ ≤ H.card * ((7 * D ^ 3 * T ^ 2) * B.card ^ 4) := Nat.mul_le_mul_left _ he'
    _ = _ := by ring

/-- Restricting both crossed differences in the mixed moment replaces the cardinality
of the full difference set by the cardinality of the allowed differences. -/
theorem full_count_le_selected_differences (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : Finset ℤ,
      (((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => (∑ i, P.eval ((p.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).filter
        (fun p => (p.1 0 : ℤ) - (p.2 0 : ℤ) ∈ H ∧
          (p.2 1 : ℤ) - (p.1 3 : ℤ) ∈ H)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (H.card : ℝ) * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, hU⟩ := uniform (4 * (lsum P).natAbs) P.natDegree (ε / 2) (by linarith)
  refine ⟨7 * (P.natDegree : ℝ) ^ 3 * C ^ 2, by
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
    positivity, ?_⟩
  intro M hM A hA H
  have hM1 : 1 ≤ M := by omega
  have hb : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ)) with hBdef
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ (M : ℤ) := by
    intro x hx
    rw [hBdef, mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have := mem_Icc.mp (hA hn)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  set R : ℝ := C * (M : ℝ) ^ (ε / 2) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) := Real.one_le_rpow hb (by linarith)
    rw [hR]; nlinarith
  have hT1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have key := eighth_le_selected_differences P hP B H ⌊R⌋₊ hT1 (by
    intro a ha b hb' c hc d hd _
    apply Nat.le_floor
    apply hU M hM1
    have e1 := abs_eval_le P M hM1 a (hB a ha)
    have e2 := abs_eval_le P M hM1 b (hB b hb')
    have e3 := abs_eval_le P M hM1 c (hB c hc)
    have e4 := abs_eval_le P M hM1 d (hB d hd)
    have : |P.eval c + P.eval d - P.eval a - P.eval b| ≤ 4 * (lsum P * (M : ℤ) ^ P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    zify
    rw [abs_of_nonneg hl]
    linarith)
  let Q := (quads B).filter (fun q => gp q ∈ H)
  have hinj : ((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => (∑ i, P.eval ((p.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).filter
        (fun p => (p.1 0 : ℤ) - (p.2 0 : ℤ) ∈ H ∧
          (p.2 1 : ℤ) - (p.1 3 : ℤ) ∈ H)).card ≤
      ((Q ×ˢ Q).filter (fun p => wt P p.1 = wt P p.2)).card := by
    apply card_le_card_of_injOn (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ((((p.1 0 : ℕ) : ℤ), ((p.2 0 : ℕ) : ℤ), ((p.1 1 : ℕ) : ℤ), ((p.1 2 : ℕ) : ℤ)),
       (((p.2 1 : ℕ) : ℤ), ((p.1 3 : ℕ) : ℤ), ((p.2 2 : ℕ) : ℤ), ((p.2 3 : ℕ) : ℤ))))
    · rintro ⟨y, z⟩ hp
      obtain ⟨hp, hgap₁, hgap₂⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hmem, hweight⟩ := mem_filter.mp hp
      obtain ⟨hy, hz⟩ := mem_product.mp hmem
      have hy' := Fintype.mem_piFinset.mp hy
      have hz' := Fintype.mem_piFinset.mp hz
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hweight
      have mB : ∀ n ∈ A, ((n : ℕ) : ℤ) ∈ B := fun n hn => mem_image_of_mem _ hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hy' 0), mB _ (hz' 0), mB _ (hy' 1), mB _ (hy' 2)⟩, hgap₁⟩,
        mem_filter.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hz' 1), mB _ (hy' 3), mB _ (hz' 2), mB _ (hz' 3)⟩, hgap₂⟩⟩, ?_⟩)
      simp only [wt]
      linarith only [hweight]
    · rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
      simp only [Prod.mk.injEq]
      constructor
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
  have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRsq : R ^ 2 = C ^ 2 * (M : ℝ) ^ ε := by
    have hpow : ((M : ℝ) ^ (ε / 2)) ^ (2 : ℕ) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (M : ℝ))]
      congr 1
      push_cast
      ring
    rw [hR, mul_pow, hpow]
  calc
    _ ≤ (((7 * P.natDegree ^ 3 * ⌊R⌋₊ ^ 2) * H.card * B.card ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast hinj.trans key
    _ = 7 * (P.natDegree : ℝ) ^ 3 * ((⌊R⌋₊ : ℕ) : ℝ) ^ 2 * H.card * (A.card : ℝ) ^ 4 := by
      rw [hBc]
      push_cast
      rfl
    _ ≤ 7 * (P.natDegree : ℝ) ^ 3 * R ^ 2 * H.card * (A.card : ℝ) ^ 4 := by
      gcongr
    _ = _ := by rw [hRsq]; ring


theorem full_count_le_difference (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card * (A.card : ℝ) ^ 4 := by
  obtain ⟨C, hC, hBound⟩ := full_count_le_selected_differences P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hBound M hM A hA _)
  intro z hz
  exact mem_filter.mpr ⟨hz, crossed_differences_mem_support A (mem_filter.mp hz).1⟩

/-- Taking `δ = ε` gives the fifth-power bound when the crossed differences are
covered by a set of cardinality at most `A.card`. -/
theorem filtered_count_le_fifth_of_selected_differences (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ H : Finset ℤ,
      (H.card : ℝ) ≤ (M : ℝ) ^ (ε - δ) * (A.card : ℝ) →
      ∀ S, S ⊆ ((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) →
      (∀ z ∈ S, (z.1 0 : ℤ) - (z.2 0 : ℤ) ∈ H ∧ (z.2 1 : ℤ) - (z.1 3 : ℤ) ∈ H) →
      (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C, hC, hCount⟩ := full_count_le_selected_differences P hP δ hδ
  refine ⟨C, hC, ?_⟩
  intro M hM A hA H hH S hS hCrossed
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hPower : (M : ℝ) ^ δ * (M : ℝ) ^ (ε - δ) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos, show δ + (ε - δ) = ε by ring]
  calc
    _ ≤ C * (M : ℝ) ^ δ * (H.card : ℝ) * (A.card : ℝ) ^ 4 :=
      (Nat.cast_le.mpr (card_le_card (fun z hz => mem_filter.mpr ⟨hS hz, hCrossed z hz⟩))).trans
        (hCount M hM A hA H)
    _ ≤ C * (M : ℝ) ^ δ * ((M : ℝ) ^ (ε - δ) * (A.card : ℝ)) * (A.card : ℝ) ^ 4 := by
      gcongr
    _ = _ := by
      calc
        _ = C * ((M : ℝ) ^ δ * (M : ℝ) ^ (ε - δ)) * (A.card : ℝ) ^ 5 := by ring
        _ = _ := by rw [hPower]

theorem filtered_count_le_fifth_of_difference (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) ≤
        (M : ℝ) ^ (ε - δ) * (A.card : ℝ) →
      ∀ S, S ⊆ ((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hCount⟩ := filtered_count_le_fifth_of_selected_differences P hP ε δ hδ
  refine ⟨C, hC, ?_⟩
  intro M hM A hA hDiff S hS
  exact hCount M hM A hA _ hDiff S hS fun z hz =>
    crossed_differences_mem_support A (mem_filter.mp (hS hz)).1

theorem filtered_count_le_fifth_of_sparse_or_dense_support
    (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((A.card : ℝ) ≤ (M : ℝ) ^ (ε - δ) ∨
        (M : ℝ) ^ (1 - (ε - δ)) ≤ (A.card : ℝ)) →
      ∀ S, S ⊆ ((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C, hC, hCount⟩ := full_count_le_difference P hP δ hδ
  refine ⟨3 * C, by positivity, ?_⟩
  intro M hM A hA hSupport S hS
  let B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ))
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hDiff : ((supportDifferences B).card : ℝ) ≤
      3 * (M : ℝ) ^ (ε - δ) * (A.card : ℝ) := by
    rcases hSupport with hSparse | hDense
    · have hCard : (supportDifferences B).card ≤ A.card * A.card := by
        unfold supportDifferences
        simpa only [card_product, hBc] using
          (card_image_le : ((B ×ˢ B).image (fun p => p.1 - p.2)).card ≤ (B ×ˢ B).card)
      calc
        _ ≤ (A.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hCard
        _ ≤ (M : ℝ) ^ (ε - δ) * (A.card : ℝ) := by gcongr
        _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · have hBounds : ∀ x ∈ B, (0 : ℤ) ≤ x ∧ x ≤ M := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
        exact ⟨by positivity, by exact_mod_cast (mem_Icc.mp (hA hn)).2⟩
      have hSub : supportDifferences B ⊆ Icc (-(M : ℤ)) (M : ℤ) := by
        intro x hx
        obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨hu, hv⟩ := mem_product.mp hp
        exact mem_Icc.mpr ⟨by linarith [(hBounds u hu).1, (hBounds v hv).2],
          by linarith [(hBounds u hu).2, (hBounds v hv).1]⟩
      have hInterval : (Icc (-(M : ℤ)) (M : ℤ)).card ≤ 3 * M := by
        rw [Int.card_Icc]
        omega
      have hPower : (M : ℝ) = (M : ℝ) ^ (ε - δ) * (M : ℝ) ^ (1 - (ε - δ)) := by
        rw [← Real.rpow_add hMpos, show ε - δ + (1 - (ε - δ)) = 1 by ring, Real.rpow_one]
      calc
        _ ≤ 3 * (M : ℝ) := by exact_mod_cast (card_le_card hSub).trans hInterval
        _ = 3 * (M : ℝ) ^ (ε - δ) * (M : ℝ) ^ (1 - (ε - δ)) := by
          rw [mul_assoc, ← hPower]
        _ ≤ _ := by gcongr
  calc
    (S.card : ℝ) ≤ C * (M : ℝ) ^ δ * (supportDifferences B).card *
        (A.card : ℝ) ^ 4 := (Nat.cast_le.mpr (card_le_card hS)).trans (hCount M hM A hA)
    _ ≤ C * (M : ℝ) ^ δ * (3 * (M : ℝ) ^ (ε - δ) * (A.card : ℝ)) *
        (A.card : ℝ) ^ 4 := by gcongr
    _ = _ := by
      have hPower : (M : ℝ) ^ δ * (M : ℝ) ^ (ε - δ) = (M : ℝ) ^ ε := by
        rw [← Real.rpow_add hMpos, show δ + (ε - δ) = ε by ring]
      calc
        _ = 3 * C * ((M : ℝ) ^ δ * (M : ℝ) ^ (ε - δ)) * (A.card : ℝ) ^ 5 := by ring
        _ = _ := by rw [hPower]

theorem filtered_count_le_fifth_of_half_lt
    (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 1 / 2 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ S, S ⊆ ((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ
        (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hBound⟩ :=
    filtered_count_le_fifth_of_sparse_or_dense_support P hP ε (ε - 1 / 2) (by linarith)
  refine ⟨C, hC, fun M hM A hA => hBound M hM A hA ?_⟩
  rw [show ε - (ε - 1 / 2) = 1 / 2 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  exact le_total _ _

end GoldbachCubicDifferenceSupport

namespace GoldbachCubicShortWindow

open Finset

private theorem sum_eq_of_shifted_cubic_eq (a b c d H : ℤ)
    (hSeparates : 4 * |a| * H ^ 3 + 4 * |b| * H ^ 2 < |c|)
    (f g : Fin 4 → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ H)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ H)
    (heq : (∑ i, (a * f i ^ 3 + b * f i ^ 2 + c * f i + d)) =
      ∑ i, (a * g i ^ 3 + b * g i ^ 2 + c * g i + d)) :
    (∑ i, f i) = ∑ i, g i := by
  let D (j : ℕ) : ℤ := (∑ i, f i ^ j) - ∑ i, g i ^ j
  have hsum (w : Fin 4 → ℤ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ H) (j : ℕ) :
      0 ≤ (∑ i, w i ^ j) ∧ (∑ i, w i ^ j) ≤ 4 * H ^ j := by
    refine ⟨sum_nonneg (fun i _ => pow_nonneg (hw i).1 _), ?_⟩
    calc
      _ ≤ ∑ _ : Fin 4, H ^ j :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ (hw i).1 (hw i).2 _)
      _ = _ := by simp
  have hD (j : ℕ) : |D j| ≤ 4 * H ^ j := by
    have hF := hsum f hf j
    have hG := hsum g hg j
    dsimp [D]
    rw [abs_le]
    constructor <;> linarith only [hF.1, hF.2, hG.1, hG.2]
  have hBalance : c * D 1 = -(a * D 3 + b * D 2) := by
    simp only [sum_add_distrib, ← mul_sum] at heq
    simp only [D, pow_one]
    linarith only [heq]
  by_contra hne
  have hD1 : 1 ≤ |D 1| := by
    have h0 : D 1 ≠ 0 := by simpa only [D, pow_one, sub_ne_zero] using hne
    have hpos := abs_pos.mpr h0
    omega
  have hLower : |c| ≤ |c * D 1| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg c) hD1
  have hUpper : |c * D 1| ≤ 4 * |a| * H ^ 3 + 4 * |b| * H ^ 2 := by
    rw [hBalance, abs_neg]
    calc
      _ ≤ |a * D 3| + |b * D 2| := abs_add_le _ _
      _ = |a| * |D 3| + |b| * |D 2| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * (4 * H ^ 3) + |b| * (4 * H ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hD 3) (abs_nonneg a))
          (mul_le_mul_of_nonneg_left (hD 2) (abs_nonneg b))
      _ = _ := by ring
  exact (not_le_of_gt hSeparates) (hLower.trans hUpper)

private theorem sum_eq_of_cubic_eq_in_short_window (a b c d N H : ℤ)
    (hSeparates : 4 * |a| * H ^ 3 + 4 * |3 * a * N + b| * H ^ 2 <
      |3 * a * N ^ 2 + 2 * b * N + c|)
    (f g : Fin 4 → ℤ) (hf : ∀ i, N ≤ f i ∧ f i ≤ N + H)
    (hg : ∀ i, N ≤ g i ∧ g i ≤ N + H)
    (heq : (∑ i, (a * f i ^ 3 + b * f i ^ 2 + c * f i + d)) =
      ∑ i, (a * g i ^ 3 + b * g i ^ 2 + c * g i + d)) :
    (∑ i, f i) = ∑ i, g i := by
  let b' := 3 * a * N + b
  let c' := 3 * a * N ^ 2 + 2 * b * N + c
  let d' := a * N ^ 3 + b * N ^ 2 + c * N + d
  have hShift (x : ℤ) :
      a * (x - N) ^ 3 + b' * (x - N) ^ 2 + c' * (x - N) + d' =
        a * x ^ 3 + b * x ^ 2 + c * x + d := by
    dsimp [b', c', d']
    ring
  have h := sum_eq_of_shifted_cubic_eq a b' c' d' H hSeparates
    (fun i => f i - N) (fun i => g i - N)
    (fun i => ⟨sub_nonneg.mpr (hf i).1, by linarith only [(hf i).2]⟩)
    (fun i => ⟨sub_nonneg.mpr (hg i).1, by linarith only [(hg i).2]⟩)
    (by simpa only [hShift] using heq)
  simp only [sum_sub_distrib] at h
  linarith only [h]

theorem sum_eq_of_polynomial_collision_in_short_window (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (N H : ℤ)
    (hSeparates : 4 * |P.coeff 3| * H ^ 3 + 4 * |3 * P.coeff 3 * N + P.coeff 2| * H ^ 2 <
      |3 * P.coeff 3 * N ^ 2 + 2 * P.coeff 2 * N + P.coeff 1|)
    (f g : Fin 4 → ℕ) (hf : ∀ i, N ≤ (f i : ℤ) ∧ (f i : ℤ) ≤ N + H)
    (hg : ∀ i, N ≤ (g i : ℤ) ∧ (g i : ℤ) ≤ N + H)
    (heq : (∑ i, P.eval (f i : ℤ)) = ∑ i, P.eval (g i : ℤ)) :
    (∑ i, f i) = ∑ i, g i := by
  have hEval (x : ℤ) :
      P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 +
        P.coeff 1 * x + P.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  have h := sum_eq_of_cubic_eq_in_short_window
    (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) N H hSeparates
    (fun i => (f i : ℤ)) (fun i => (g i : ℤ)) hf hg (by simpa only [hEval] using heq)
  exact_mod_cast h

end GoldbachCubicShortWindow

namespace GoldbachCubicSelectedPairs

open Finset

def linearSum {A : Finset ℕ} {n : ℕ} (v : Fin n → ↥A) : ℤ :=
  ∑ i, ((v i : ℕ) : ℤ)

def polynomialSum (P : Polynomial ℤ) {A : Finset ℕ} {n : ℕ} (v : Fin n → ↥A) : ℤ :=
  ∑ i, P.eval ((v i : ℕ) : ℤ)

def firstPairAndDefect {A : Finset ℕ} (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
    (↥A × ↥A) × ℤ :=
  ((z.1 0, z.2 0), linearSum z.1 - linearSum z.2)

private def tailPair {A : Finset ℕ} (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
    (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
  (fun i => z.1 i.succ, fun i => z.2 i.succ)

def pairWeightDifference (P : Polynomial ℤ) {A : Finset ℕ} (p : ↥A × ↥A) : ℤ :=
  P.eval ((p.2 : ℕ) : ℤ) - P.eval ((p.1 : ℕ) : ℤ)

def tailShift (P : Polynomial ℤ) {A : Finset ℕ} (k : (↥A × ↥A) × ℤ) : ℤ × ℤ :=
  (k.2 - (k.1.1 : ℕ) + (k.1.2 : ℕ), pairWeightDifference P k.1)

private def tailLabel (P : Polynomial ℤ) {A : Finset ℕ} (f : Fin 3 → ↥A) : ℤ × ℤ :=
  (linearSum f, polynomialSum P f)

def tailCorrelation (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) : ℕ :=
  ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => tailLabel P z.1 = tailLabel P z.2 + s)).card

/-- Retain the shifted tail correlations as weights when counting by labels. -/
theorem card_le_sum_tail_correlations (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (K : Finset ((↥A × ↥A) × ℤ))
    (hS : ∀ z ∈ S, polynomialSum P z.1 = polynomialSum P z.2 ∧ firstPairAndDefect z ∈ K) :
    S.card ≤ ∑ k ∈ K, tailCorrelation P A (tailShift P k) := by
  classical
  have hLinear (f : Fin 4 → ↥A) :
      linearSum f = ((f 0 : ℕ) : ℤ) + ∑ i : Fin 3, ((f i.succ : ℕ) : ℤ) := by
    unfold linearSum
    rw [Fin.sum_univ_succ]
  have hWeight (f : Fin 4 → ↥A) :
      polynomialSum P f = P.eval ((f 0 : ℕ) : ℤ) +
        ∑ i : Fin 3, P.eval ((f i.succ : ℕ) : ℤ) := by
    unfold polynomialSum
    rw [Fin.sum_univ_succ]
  have hFiber (k : (↥A × ↥A) × ℤ) :
      (S.filter (fun z => firstPairAndDefect z = k)).card ≤
        tailCorrelation P A (tailShift P k) := by
      apply card_le_card_of_injOn tailPair
      · intro z hz
        obtain ⟨hz, hk⟩ := mem_filter.mp (mem_coe.mp hz)
        have hfirst : z.1 0 = k.1.1 := congrArg (fun t => t.1.1) hk
        have hsecond : z.2 0 = k.1.2 := congrArg (fun t => t.1.2) hk
        have hd := congrArg Prod.snd hk
        have hw := (hS z hz).1
        simp only [firstPairAndDefect] at hd
        rw [hLinear z.1, hLinear z.2] at hd
        rw [hWeight z.1, hWeight z.2] at hw
        apply mem_coe.mpr
        apply mem_filter.mpr
        refine ⟨mem_univ _, Prod.ext ?_ ?_⟩
        · dsimp [tailLabel, tailShift, tailPair, linearSum]
          rw [← hfirst, ← hsecond]
          linarith only [hd]
        · dsimp [tailLabel, tailShift, pairWeightDifference, tailPair, polynomialSum]
          rw [← hfirst, ← hsecond]
          linarith only [hw]
      · intro x hx y hy eqTail
        have ex := (mem_filter.mp (mem_coe.mp hx)).2
        have ey := (mem_filter.mp (mem_coe.mp hy)).2
        have e := ex.trans ey.symm
        apply Prod.ext
        · funext i
          refine Fin.cases (congrArg (fun t => t.1.1) e) (fun j => ?_) i
          exact congrArg (fun t => t.1 j) eqTail
        · funext i
          refine Fin.cases (congrArg (fun t => t.1.2) e) (fun j => ?_) i
          exact congrArg (fun t => t.2 j) eqTail
  have hDecomp : S.card = ∑ k ∈ K, (S.filter (fun z => firstPairAndDefect z = k)).card :=
    card_eq_sum_card_fiberwise (fun z hz => (hS z hz).2)
  rw [hDecomp]
  exact sum_le_sum (fun k _ => hFiber k)

def pairWeightEnergy (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ((univ : Finset ((↥A × ↥A) × (↥A × ↥A))).filter
    (fun p => pairWeightDifference P p.1 = pairWeightDifference P p.2)).card

/-- Equal tail shifts force equal polynomial gaps. Once both anchor pairs and
one defect are specified, equality of the linear shifts determines the other defect. -/
theorem defect_layer_weight_sq_le (P : Polynomial ℤ) {A : Finset ℕ}
    (K : Finset ((↥A × ↥A) × ℤ)) (I : Finset ℤ) (hI : ∀ k ∈ K, k.2 ∈ I)
    (r : ℤ × ℤ → ℕ) :
    (∑ k ∈ K, r (tailShift P k)) ^ 2 ≤ I.card * pairWeightEnergy P A *
      ∑ s ∈ K.image (tailShift P), (r s) ^ 2 := by
  classical
  let σ := tailShift (A := A) P
  let D := K.image σ
  let m (s : ℤ × ℤ) := (K.filter (fun k => σ k = s)).card
  have hD : ∀ k ∈ K, σ k ∈ D := fun k hk => mem_image_of_mem σ hk
  have hGroup : (∑ k ∈ K, r (σ k)) = ∑ s ∈ D, m s * r s := by
    rw [← sum_fiberwise_of_maps_to hD (fun k => r (σ k))]
    apply sum_congr rfl
    intro s _
    have hEq : (∑ k ∈ K.filter (fun k => σ k = s), r (σ k)) =
        ∑ _k ∈ K.filter (fun k => σ k = s), r s :=
      sum_congr rfl fun k hk => congrArg r (mem_filter.mp hk).2
    rw [hEq]
    simp [m]
  have hEnergy : (∑ s ∈ D, (m s) ^ 2) ≤ I.card * pairWeightEnergy P A := by
    rw [← Taskdda5bdAux.pair_card K σ D hD]
    unfold pairWeightEnergy
    rw [← card_product]
    apply card_le_card_of_injOn
      (fun p : ((↥A × ↥A) × ℤ) × ((↥A × ↥A) × ℤ) => (p.1.2, p.1.1, p.2.1))
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp (mem_coe.mp hp)
      exact mem_coe.mpr (mem_product.mpr ⟨hI _ (mem_product.mp hp).1,
        mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he⟩⟩)
    · rintro ⟨⟨a, u⟩, ⟨b, v⟩⟩ hp ⟨⟨a', u'⟩, ⟨b', v'⟩⟩ hq eq
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      have ep := congrArg Prod.fst (mem_filter.mp (mem_coe.mp hp)).2
      have eq' := congrArg Prod.fst (mem_filter.mp (mem_coe.mp hq)).2
      dsimp [σ, tailShift] at ep eq'
      have hv : v = v' := by linarith only [ep, eq']
      subst v'
      rfl
  change (∑ k ∈ K, r (σ k)) ^ 2 ≤ _ * ∑ s ∈ D, (r s) ^ 2
  rw [hGroup]
  exact (sum_mul_sq_le_sq_mul_sq D m r).trans (Nat.mul_le_mul_right _ hEnergy)

theorem card_sq_le_defect_layer_energy (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (K : Finset ((↥A × ↥A) × ℤ))
    (I : Finset ℤ) (hI : ∀ k ∈ K, k.2 ∈ I)
    (hS : ∀ z ∈ S, polynomialSum P z.1 = polynomialSum P z.2 ∧ firstPairAndDefect z ∈ K) :
    S.card ^ 2 ≤ I.card * pairWeightEnergy P A *
      ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s) ^ 2 :=
  (Nat.pow_le_pow_left (card_le_sum_tail_correlations P S K hS) 2).trans
    (defect_layer_weight_sq_le P K I hI (tailCorrelation P A))

/-- A bound on the pair energy gives a lower bound on how many shifts the
unrestricted label set occupies. -/
theorem ambient_labels_card_sq_le (P : Polynomial ℤ) (A : Finset ℕ) (I : Finset ℤ) :
    let K := (univ : Finset (↥A × ↥A)) ×ˢ I
    K.card ^ 2 ≤ I.card * pairWeightEnergy P A * (K.image (tailShift P)).card := by
  classical
  dsimp only
  simpa using defect_layer_weight_sq_le P ((univ : Finset (↥A × ↥A)) ×ˢ I) I
    (fun k hk => (mem_product.mp hk).2) (fun _ => 1)

theorem pairWeightEnergy_le (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (pairWeightEnergy P A : ℝ) ≤ C * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by
  classical
  open Taskdda5bdAux in
  obtain ⟨C, hC, hUniform⟩ := uniform (2 * (lsum P).natAbs) P.natDegree δ hδ
  open Taskdda5bdAux in
  refine ⟨(P.natDegree : ℝ) ^ 2 + (P.natDegree : ℝ) * C, by positivity, ?_⟩
  intro M hM A hA
  let B := A.image (fun n : ℕ => (n : ℤ))
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hM1 : 1 ≤ M := by omega
  have hMδ : (1 : ℝ) ≤ (M : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast hM1) hδ.le
  set R := C * (M : ℝ) ^ δ with hRdef
  have hR : 0 ≤ R := by positivity
  open Taskdda5bdAux in
  have hFour := four_le P B ⌊R⌋₊ hP (by
    intro b hb d hd _
    have hBox (x : ℤ) (hx : x ∈ B) : 1 ≤ x ∧ x ≤ (M : ℤ) := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact_mod_cast mem_Icc.mp (hA hn)
    apply Nat.le_floor
    apply hUniform M hM1
    have hAbs := abs_sub (P.eval d) (P.eval b)
    have hLim := add_le_add (abs_eval_le P M hM1 d (hBox d hd))
      (abs_eval_le P M hM1 b (hBox b hb))
    have hMass : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
    zify
    rw [abs_of_nonneg hMass]
    linarith only [hAbs, hLim])
  open Taskdda5bdAux in
  have hCard : pairWeightEnergy P A ≤ (four P B).card := by
    unfold pairWeightEnergy
    apply card_le_card_of_injOn (fun p : (↥A × ↥A) × (↥A × ↥A) =>
      ((((p.1.2 : ℕ) : ℤ)), ((p.2.1 : ℕ) : ℤ), ((p.2.2 : ℕ) : ℤ), ((p.1.1 : ℕ) : ℤ)))
    · intro p hp
      have hEq := (mem_filter.mp (mem_coe.mp hp)).2
      dsimp only [pairWeightDifference] at hEq
      have hMem (x : ↥A) : ((x : ℕ) : ℤ) ∈ B := mem_image_of_mem _ x.property
      exact mem_coe.mpr (mem_filter.mpr ⟨(mem_quads B).mpr
        ⟨hMem _, hMem _, hMem _, hMem _⟩, by linarith only [hEq]⟩)
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj, Subtype.coe_inj] at h
      simp only [Prod.mk.injEq]
      tauto
  have hFloor : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le hR
  calc
    _ ≤ ((P.natDegree : ℝ) ^ 2 + (P.natDegree : ℝ) * (⌊R⌋₊ : ℕ)) * (A.card : ℝ) ^ 2 := by
      rw [← hBc]
      exact_mod_cast hCard.trans hFour
    _ ≤ ((P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ δ + (P.natDegree : ℝ) * R) *
        (A.card : ℝ) ^ 2 := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) hMδ
    _ = _ := by rw [hRdef]; ring

/-- The fixed-linear-defect estimate controls every translated tail correlation. -/
theorem tailCorrelation_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ s : ℤ × ℤ, (tailCorrelation P A s : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  classical
  obtain ⟨C, hC, hBound⟩ := Conjectures.Goldbach.CubicFixedLinearDefect P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA s
  have hDiag : (tailCorrelation P A 0 : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h := hBound M hM A hA 0
    dsimp only at h
    unfold tailCorrelation
    exact le_trans (Nat.cast_le.mpr (card_le_card (fun z hz => by
      have he := (mem_filter.mp hz).2
      rw [add_zero] at he
      exact mem_filter.mpr ⟨mem_univ _,
        (congrArg Prod.snd he), sub_eq_zero.mpr (congrArg Prod.fst he)⟩))) h
  have hShift : Function.Injective (fun t : ℤ × ℤ => t + s) :=
    fun _ _ h => add_right_cancel h
  have hc : tailCorrelation P A s ≤ tailCorrelation P A 0 := by
    convert Conjectures.Goldbach.PatternAutocorrelation.shifted_le_diagonal (tailLabel P) _ hShift
      using 1 <;> apply congrArg Finset.card <;> ext z <;> simp
  exact (Nat.cast_le.mpr hc).trans hDiag

theorem card_le_of_first_pairs_and_defects (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (K : Finset ((↥A × ↥A) × ℤ)),
        (∀ z ∈ S, polynomialSum P z.1 = polynomialSum P z.2 ∧ firstPairAndDefect z ∈ K) →
        (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 * (K.card : ℝ) := by
  obtain ⟨C, hC, hCorrelation⟩ := tailCorrelation_le P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA S K hS
  calc
    _ ≤ ∑ k ∈ K, (tailCorrelation P A (tailShift P k) : ℝ) := by
      exact_mod_cast card_le_sum_tail_correlations P S K hS
    _ ≤ ∑ _k ∈ K, C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
      sum_le_sum (fun k _ => hCorrelation M hM A hA (tailShift P k))
    _ = _ := by simp [mul_comm]

private theorem card_tailPairs_eq_sum (P : Polynomial ℤ) (A : Finset ℕ)
    (D : Finset (ℤ × ℤ)) :
    ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
      (fun t => tailLabel P t.1 - tailLabel P t.2 ∈ D)).card =
      ∑ s ∈ D, tailCorrelation P A s := by
  classical
  let d (t : (Fin 3 → ↥A) × (Fin 3 → ↥A)) := tailLabel P t.1 - tailLabel P t.2
  let T := univ.filter (fun t => d t ∈ D)
  change T.card = _
  rw [card_eq_sum_card_fiberwise (fun t ht => (mem_filter.mp ht).2 : ∀ t ∈ T, d t ∈ D)]
  apply sum_congr rfl
  intro s hs
  unfold tailCorrelation
  apply congrArg Finset.card
  ext t
  have he : d t = s ↔ tailLabel P t.1 = tailLabel P t.2 + s := by
    simp only [d, sub_eq_iff_eq_add, add_comm s]
  simp only [T, mem_filter, mem_univ, true_and]
  exact ⟨fun h => he.mp h.2, fun h => ⟨(he.mpr h) ▸ hs, he.mpr h⟩⟩

/-- A tail with a feasible shift can be extended to an eighth-moment collision.
Distinct tails remain distinct after extension. -/
theorem sum_tailCorrelations_le_eighth (P : Polynomial ℤ) {A : Finset ℕ}
    (K : Finset ((↥A × ↥A) × ℤ)) :
    (∑ s ∈ K.image (tailShift P), tailCorrelation P A s) ≤
      (((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun z => ∑ i, P.eval (z.1 i : ℤ) = ∑ i, P.eval (z.2 i : ℤ))).card := by
  classical
  let D := K.image (tailShift P)
  let d (t : (Fin 3 → ↥A) × (Fin 3 → ↥A)) := tailLabel P t.1 - tailLabel P t.2
  let T := univ.filter (fun t => d t ∈ D)
  change (∑ s ∈ D, tailCorrelation P A s) ≤ _
  rw [← card_tailPairs_eq_sum]
  change T.card ≤ _
  have hKey (t) (ht : t ∈ T) : ∃ k : (↥A × ↥A) × ℤ, k ∈ K ∧ tailShift P k = d t :=
    mem_image.mp (mem_filter.mp ht).2
  let prepend (a : ↥A) (f : Fin 3 → ↥A) : Fin 4 → ℕ :=
    Fin.cons (a : ℕ) (fun i => (f i : ℕ))
  let extend (t : (Fin 3 → ↥A) × (Fin 3 → ↥A)) : (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
    if ht : t ∈ T then
      let k := (hKey t ht).choose
      (prepend k.1.1 t.1, prepend k.1.2 t.2)
    else (fun _ => 0, fun _ => 0)
  have hPrepend (a : ↥A) (f : Fin 3 → ↥A) :
      prepend a f ∈ Fintype.piFinset (fun _ : Fin 4 => A) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a.property
    · exact (f j).property
  apply card_le_card_of_injOn extend
  · intro t ht
    have ht' : t ∈ T := mem_coe.mp ht
    let k := (hKey t ht').choose
    have hk : tailShift P k = d t := (hKey t ht').choose_spec.2
    have hw := congrArg Prod.snd hk
    change P.eval ((k.1.2 : ℕ) : ℤ) - P.eval ((k.1.1 : ℕ) : ℤ) =
      polynomialSum P t.1 - polynomialSum P t.2 at hw
    rw [show extend t = (prepend k.1.1 t.1, prepend k.1.2 t.2) by simp [extend, ht', k]]
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hPrepend _ _, hPrepend _ _⟩, ?_⟩)
    have hWeight (a : ↥A) (f : Fin 3 → ↥A) :
        (∑ i, P.eval (prepend a f i : ℤ)) =
          P.eval ((a : ℕ) : ℤ) + polynomialSum P f := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [hWeight, hWeight]
    linarith only [hw]
  · intro t ht u hu h
    have ht' : t ∈ T := mem_coe.mp ht
    have hu' : u ∈ T := mem_coe.mp hu
    simp only [extend, dite_eq_left ht', dite_eq_left hu'] at h
    apply Prod.ext <;> funext i <;> apply Subtype.ext
    · exact congrArg (fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => z.1 i.succ) h
    · exact congrArg (fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => z.2 i.succ) h

/-- The finite counting form of the preprint's Theorem F, supplied by
`Taskdda5bdAux.main`. -/
theorem tail_energy_le_of_theorem_F (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ K : Finset ((↥A × ↥A) × ℤ),
        (∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) ≤
          C * (M : ℝ) ^ (1 + δ) * (A.card : ℝ) ^ 7 := by
  obtain ⟨C₁, hC₁, hPointwise⟩ := tailCorrelation_le P hP (δ / 2) (by positivity)
  obtain ⟨C₂, hC₂, hEighth⟩ := Taskdda5bdAux.main P hP.ge (1 + δ / 2) (by linarith)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro M hM A hA K
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    _ ≤ ∑ s ∈ K.image (tailShift P),
        (C₁ * (M : ℝ) ^ (δ / 2) * (A.card : ℝ) ^ 3) * tailCorrelation P A s := by
      apply sum_le_sum
      intro s _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hPointwise M hM A hA s) (Nat.cast_nonneg _)
    _ = (C₁ * (M : ℝ) ^ (δ / 2) * (A.card : ℝ) ^ 3) *
        ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) := by rw [mul_sum]
    _ ≤ (C₁ * (M : ℝ) ^ (δ / 2) * (A.card : ℝ) ^ 3) *
        (C₂ * (M : ℝ) ^ (1 + δ / 2) * (A.card : ℝ) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (hEighth M hM A hA)
      exact_mod_cast sum_tailCorrelations_le_eighth P K
    _ = _ := by
      have hPow : (M : ℝ) ^ (1 + δ) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) := by
        rw [← Real.rpow_add hMpos]
        congr 1
        ring
      rw [hPow]
      ring

/-- The shift fibers partition the pairs of triples on the given support. -/
theorem sum_tailCorrelations_le (P : Polynomial ℤ) (A : Finset ℕ) (D : Finset (ℤ × ℤ)) :
    (∑ s ∈ D, tailCorrelation P A s) ≤ A.card ^ 6 := by
  classical
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := univ
  rw [← card_tailPairs_eq_sum]
  calc
    _ ≤ U.card := card_filter_le _ _
    _ = _ := by simp [U, Fintype.card_pi, ← pow_add]

theorem tail_energy_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ K : Finset ((↥A × ↥A) × ℤ),
        (∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) ≤
          C * (M : ℝ) ^ δ * (A.card : ℝ) ^ 8 * min (A.card : ℝ) ((M : ℝ) / A.card) := by
  obtain ⟨C₁, hC₁, hPointwise⟩ := tailCorrelation_le P hP δ hδ
  obtain ⟨C₂, hC₂, hDense⟩ := tail_energy_le_of_theorem_F P hP δ hδ
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM A hA K
  by_cases hA0 : A.card = 0
  · have hEmpty : A = ∅ := card_eq_zero.mp hA0
    subst A
    have hK : K = ∅ := eq_empty_of_forall_notMem (fun k _ => notMem_empty _ k.1.1.property)
    simp [hK]
  have hN : (0 : ℝ) < A.card := by exact_mod_cast (Nat.pos_of_ne_zero hA0)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMδ : (M : ℝ) ^ (1 + δ) = (M : ℝ) * (M : ℝ) ^ δ := by
    rw [Real.rpow_add hMpos, Real.rpow_one]
  have hSparse :
      (∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) ≤
        C₁ * (M : ℝ) ^ δ * (A.card : ℝ) ^ 8 * (A.card : ℝ) := by
    calc
      _ ≤ ∑ s ∈ K.image (tailShift P),
          (C₁ * (M : ℝ) ^ δ * (A.card : ℝ) ^ 3) * tailCorrelation P A s := by
        apply sum_le_sum
        intro s _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hPointwise M hM A hA s) (Nat.cast_nonneg _)
      _ ≤ (C₁ * (M : ℝ) ^ δ * (A.card : ℝ) ^ 3) * (A.card : ℝ) ^ 6 := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast sum_tailCorrelations_le P A (K.image (tailShift P))
      _ = _ := by ring
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · exact hSparse.trans (by gcongr; exact le_max_left _ _)
  · refine (hDense M hM A hA K).trans ?_
    rw [hMδ, show (max C₁ C₂) * (M : ℝ) ^ δ * (A.card : ℝ) ^ 8 * ((M : ℝ) / A.card) =
      (max C₁ C₂) * ((M : ℝ) * (M : ℝ) ^ δ) * (A.card : ℝ) ^ 7 by
        field_simp]
    gcongr
    exact le_max_right _ _

theorem card_le_of_defect_layer_budget (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (K : Finset ((↥A × ↥A) × ℤ))
        (I : Finset ℤ) (B : ℝ), 0 ≤ B →
        (∀ k ∈ K, k.2 ∈ I) →
        (∀ z ∈ S, polynomialSum P z.1 = polynomialSum P z.2 ∧ firstPairAndDefect z ∈ K) →
        (I.card : ℝ) * (∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) ≤
          B * (M : ℝ) ^ δ * (A.card : ℝ) ^ 8 →
        (S.card : ℝ) ≤ C * Real.sqrt B * (M : ℝ) ^ δ * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hPair⟩ := pairWeightEnergy_le P hP.ge δ hδ
  refine ⟨Real.sqrt C, Real.sqrt_pos_of_pos hC, ?_⟩
  intro M hM A hA S K I B hB hI hS hBudget
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  calc
    (S.card : ℝ) ^ 2 ≤ (I.card : ℝ) * (pairWeightEnergy P A : ℝ) *
        ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2 := by
      exact_mod_cast card_sq_le_defect_layer_energy P S K I hI hS
    _ = (pairWeightEnergy P A : ℝ) *
        ((I.card : ℝ) * ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) := by ring
    _ ≤ (C * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2) *
        (B * (M : ℝ) ^ δ * (A.card : ℝ) ^ 8) :=
      mul_le_mul (hPair M hM A hA) hBudget (by positivity) (by positivity)
    _ = (Real.sqrt C * Real.sqrt B * (M : ℝ) ^ δ * (A.card : ℝ) ^ 5) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hB]
      ring

def defectLayer {A : Finset ℕ} (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)))
    (I : Finset ℤ) : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)) :=
  S.filter (fun z => (firstPairAndDefect z).2 ∈ I)

noncomputable def defectLayerRootSum (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (L : Finset (Finset ℤ)) : ℝ :=
  ∑ I ∈ L, let K := (defectLayer S I).image firstPairAndDefect
    Real.sqrt (((K.image Prod.snd).card : ℝ) *
      ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2)

private def defects {A : Finset ℕ} (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    Finset ℤ :=
  S.image (fun z => (firstPairAndDefect z).2)

private def defectShifts (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (d : ℤ) : Finset (ℤ × ℤ) :=
  ((defectLayer S {d}).image firstPairAndDefect).image (tailShift P)

private def singlePairShift (P : Polynomial ℤ) {A : Finset ℕ} (q : ↥A × ↥A) : ℤ × ℤ :=
  (((q.2 : ℕ) : ℤ) - (q.1 : ℕ), pairWeightDifference P q)

private def singlePairFiber (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) :
    Finset (↥A × ↥A) := univ.filter (fun q => singlePairShift P q = s)

private def cancelledTailPair {A : Finset ℕ} (q u : ↥A × ↥A)
    (σ τ : Equiv.Perm (Fin 3)) : (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
  (![q.2, u.1, u.2] ∘ σ, ![q.1, u.1, u.2] ∘ τ)

private noncomputable def doubleCancellationFiber (P : Polynomial ℤ) (A : Finset ℕ)
    (s : ℤ × ℤ) : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := by
  classical
  exact (singlePairFiber P A s ×ˢ univ).image
    (fun (p : (↥A × ↥A) × ((↥A × ↥A) × (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))) =>
      cancelledTailPair p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Counts the tail pairs in which two positions on each side can be cancelled. -/
noncomputable def doubleCancellationCorrelation (P : Polynomial ℤ) (A : Finset ℕ)
    (s : ℤ × ℤ) : ℕ :=
  (doubleCancellationFiber P A s).card

private theorem cancelledTailPair_label (P : Polynomial ℤ) {A : Finset ℕ}
    (q u : ↥A × ↥A) (σ τ : Equiv.Perm (Fin 3)) :
    let z := cancelledTailPair q u σ τ
    tailLabel P z.1 = tailLabel P z.2 + singlePairShift P q := by
  have hPerm (v : Fin 3 → ↥A) (π : Equiv.Perm (Fin 3)) :
      tailLabel P (v ∘ π) = tailLabel P v :=
    Prod.ext (Equiv.sum_comp π (fun i => ((v i : ℕ) : ℤ)))
      (Equiv.sum_comp π (fun i => P.eval ((v i : ℕ) : ℤ)))
  simp only [cancelledTailPair, hPerm]
  apply Prod.ext
  · simp only [tailLabel, linearSum, singlePairShift, Prod.fst_add, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  · simp only [tailLabel, polynomialSum, singlePairShift, pairWeightDifference, Prod.snd_add,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring

theorem doubleCancellationCorrelation_le_tailCorrelation (P : Polynomial ℤ) (A : Finset ℕ)
    (s : ℤ × ℤ) : doubleCancellationCorrelation P A s ≤ tailCorrelation P A s := by
  classical
  unfold doubleCancellationCorrelation doubleCancellationFiber tailCorrelation
  apply card_le_card
  intro z hz
  obtain ⟨⟨q, u, σ, τ⟩, hq, rfl⟩ := mem_image.mp hz
  have hs := (mem_filter.mp (mem_product.mp hq).1).2
  exact mem_filter.mpr ⟨mem_univ _, hs ▸ cancelledTailPair_label P q u σ τ⟩

private def tailFiber (P : Polynomial ℤ) (A : Finset ℕ) (k : ℕ) (s : ℤ × ℤ) :
    Finset ((Fin k → ↥A) × (Fin k → ↥A)) :=
  univ.filter fun z => (linearSum z.1, polynomialSum P z.1) =
    (linearSum z.2, polynomialSum P z.2) + s

private def disjointTailFiber (P : Polynomial ℤ) (A : Finset ℕ) (k : ℕ) (s : ℤ × ℤ) :
    Finset ((Fin k → ↥A) × (Fin k → ↥A)) :=
  (tailFiber P A k s).filter fun z => ∀ i j, z.1 i ≠ z.2 j

private def removeTailMatch {A : Finset ℕ}
    (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) (i j : Fin 3) :
    (Fin 2 → ↥A) × (Fin 2 → ↥A) :=
  (i.removeNth z.1, j.removeNth z.2)

/-- Exactly one pair can be erased, including when one row has repeated entries. -/
def singleCancellationCorrelation (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) : ℕ :=
  ((tailFiber P A 3 s).filter fun z =>
    ∃ i j, z.1 i = z.2 j ∧ ∀ p q, (removeTailMatch z i j).1 p ≠ (removeTailMatch z i j).2 q).card

/-- The tail pairs whose rows have disjoint coordinate sets. -/
def disjointTailCorrelation (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) : ℕ :=
  (disjointTailFiber P A 3 s).card


private def twoTailMatches {A : Finset ℕ}
    (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) : Prop :=
  ∃ i j p q : Fin 3, i ≠ p ∧ j ≠ q ∧ z.1 i = z.2 j ∧ z.1 p = z.2 q

private theorem mem_doubleCancellationFiber (P : Polynomial ℤ) {A : Finset ℕ}
    (s : ℤ × ℤ) (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) :
    z ∈ doubleCancellationFiber P A s ↔ z ∈ tailFiber P A 3 s ∧ twoTailMatches z := by
  classical
  constructor
  · intro hz
    obtain ⟨⟨r, u, σ, τ⟩, hr, rfl⟩ := mem_image.mp hz
    have hs := (mem_filter.mp (mem_product.mp hr).1).2
    refine ⟨mem_filter.mpr ⟨mem_univ _, hs ▸ cancelledTailPair_label P r u σ τ⟩,
      σ.symm 1, τ.symm 1, σ.symm 2, τ.symm 2,
      σ.symm.injective.ne (by decide), τ.symm.injective.ne (by decide), ?_, ?_⟩ <;>
      simp [cancelledTailPair, Function.comp_def]
  · rintro ⟨hz, i, j, p, q, hip, hjq, hij, hpq⟩
    have hPerm : ∀ i p : Fin 3, i ≠ p →
        ∃ σ : Equiv.Perm (Fin 3), σ i = 1 ∧ σ p = 2 := by decide
    obtain ⟨σ, hσi, hσp⟩ := hPerm i p hip
    obtain ⟨τ, hτj, hτq⟩ := hPerm j q hjq
    let r := (z.2 (τ.symm 0), z.1 (σ.symm 0))
    let u := (z.1 i, z.1 p)
    have hσi' := σ.symm_apply_eq.mpr hσi.symm
    have hσp' := σ.symm_apply_eq.mpr hσp.symm
    have hτj' := τ.symm_apply_eq.mpr hτj.symm
    have hτq' := τ.symm_apply_eq.mpr hτq.symm
    have he : cancelledTailPair r u σ τ = z := by
      apply Prod.ext <;> funext k
      · obtain ⟨l, rfl⟩ := σ.symm.surjective k
        fin_cases l <;> simp [cancelledTailPair, Function.comp_def, r, u, hσi', hσp', hσi, hσp]
      · obtain ⟨l, rfl⟩ := τ.symm.surjective k
        fin_cases l <;> simp [cancelledTailPair, Function.comp_def, r, u, hτj', hτq', hτj, hτq, hij, hpq]
    have hr := cancelledTailPair_label P r u σ τ
    dsimp only at hr
    rw [he] at hr
    have hs : singlePairShift P r = s := add_left_cancel (hr.symm.trans (mem_filter.mp hz).2)
    exact mem_image.mpr ⟨(r, u, σ, τ),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, mem_univ _⟩, he⟩

private theorem oneTailMatch_iff {A : Finset ℕ}
    (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) :
    (∃ i j, z.1 i = z.2 j ∧
      ∀ p q, (removeTailMatch z i j).1 p ≠ (removeTailMatch z i j).2 q) ↔
    (∃ i j, z.1 i = z.2 j) ∧ ¬twoTailMatches z := by
  constructor
  · rintro ⟨i, j, hij, hDisj⟩
    refine ⟨⟨i, j, hij⟩, ?_⟩
    have hCross (a b : Fin 3) (he : z.1 a = z.2 b) : a = i ∨ b = j := by
      by_contra! h
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq h.1
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq h.2
      exact hDisj p q he
    rintro ⟨a, b, c, d, hac, hbd, hab, hcd⟩
    rcases hCross a b hab with rfl | rfl
    · rcases hCross c d hcd with rfl | rfl
      · exact hac rfl
      · rcases hCross c b (hcd.trans (hij.symm.trans hab)) with he | he
        · exact hac he.symm
        · exact hbd he
    · rcases hCross c d hcd with rfl | rfl
      · rcases hCross a d (hab.trans (hij.symm.trans hcd)) with he | he
        · exact hac he
        · exact hbd he.symm
      · exact hbd rfl
  · rintro ⟨⟨i, j, hij⟩, hn⟩
    exact ⟨i, j, hij, fun p q he => hn ⟨i, j, i.succAbove p, j.succAbove q,
      (Fin.succAbove_ne i p).symm, (Fin.succAbove_ne j q).symm, hij, he⟩⟩

/-- The three counts partition the ordered shifted tail pairs. -/
theorem tailCorrelation_eq_cancellation_sum (P : Polynomial ℤ) (A : Finset ℕ)
    (s : ℤ × ℤ) : tailCorrelation P A s = doubleCancellationCorrelation P A s +
      singleCancellationCorrelation P A s + disjointTailCorrelation P A s := by
  classical
  let T := tailFiber P A 3 s
  let C := T.filter (fun z => ∃ i j, z.1 i = z.2 j)
  have hDouble : doubleCancellationFiber P A s = C.filter twoTailMatches := by
    ext z
    rw [mem_doubleCancellationFiber]
    simp only [C, T, mem_filter]
    exact ⟨fun ⟨hz, hm⟩ => ⟨⟨hz, by obtain ⟨i, j, _, _, _, _, h, _⟩ := hm; exact ⟨i, j, h⟩⟩, hm⟩,
      fun ⟨⟨hz, _⟩, hm⟩ => ⟨hz, hm⟩⟩
  have hOne : singleCancellationCorrelation P A s = (C.filter fun z => ¬twoTailMatches z).card := by
    unfold singleCancellationCorrelation
    congr 1
    ext z
    simp only [C, T, mem_filter, oneTailMatch_iff, and_assoc]
  have hNone : disjointTailCorrelation P A s =
      (T.filter fun z => ¬∃ i j, z.1 i = z.2 j).card := by
    unfold disjointTailCorrelation disjointTailFiber
    congr 1
    ext z
    simp [T]
  change T.card = _
  rw [doubleCancellationCorrelation, hDouble, hOne, hNone, card_filter_add_card_filter_not]
  exact (card_filter_add_card_filter_not (s := T) (fun z => ∃ i j, z.1 i = z.2 j)).symm

theorem singleCancellationCorrelation_le (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) :
    singleCancellationCorrelation P A s ≤ 9 * A.card * (disjointTailFiber P A 2 s).card := by
  classical
  let T := (tailFiber P A 3 s).filter fun z =>
    ∃ i j, z.1 i = z.2 j ∧ ∀ p q, (removeTailMatch z i j).1 p ≠ (removeTailMatch z i j).2 q
  let insert (x : (Fin 3 × Fin 3) ×
      (↥A × ((Fin 2 → ↥A) × (Fin 2 → ↥A)))) : (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (x.1.1.insertNth x.2.1 x.2.2.1, x.1.2.insertNth x.2.1 x.2.2.2)
  have hCount : T.card ≤
      ((univ : Finset (Fin 3 × Fin 3)) ×ˢ ((univ : Finset ↥A) ×ˢ
        disjointTailFiber P A 2 s)).card := by
    apply card_le_card_of_surjOn insert
    intro z hz
    obtain ⟨hz, i, j, he, hDisj⟩ := mem_filter.mp (mem_coe.mp hz : z ∈ T)
    have hShift := (mem_filter.mp hz).2
    let z' := removeTailMatch z i j
    have hShift' : z' ∈ tailFiber P A 2 s := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, Prod.ext ?_ ?_⟩
      · have hl := congrArg Prod.fst hShift
        simp only [linearSum, Prod.fst_add] at hl ⊢
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, he] at hl
        dsimp [z', removeTailMatch, Fin.removeNth]
        omega
      · have hp := congrArg Prod.snd hShift
        simp only [polynomialSum, Prod.snd_add] at hp ⊢
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, he] at hp
        dsimp [z', removeTailMatch, Fin.removeNth]
        omega
    refine ⟨((i, j), z.1 i, z'), mem_coe.mpr (mem_product.mpr
      ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨hShift', hDisj⟩⟩⟩), ?_⟩
    apply Prod.ext <;> funext p
    · induction p using i.succAboveCases <;> simp [insert, z', removeTailMatch, Fin.removeNth]
    · induction p using j.succAboveCases <;> simp [insert, z', removeTailMatch, Fin.removeNth, he]
  simpa [singleCancellationCorrelation, T, card_product, Fintype.card_prod, mul_assoc] using hCount


private theorem cubic_eval_expansion (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

private def pairCompletionProduct (P : Polynomial ℤ) (s : ℤ × ℤ) (a : ℤ) : ℤ :=
  s.2 - P.eval a + P.eval (a - s.1)

private theorem disjointPairFiber_le_divisors (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {A : Finset ℕ} (s : ℤ × ℤ) :
    (disjointTailFiber P A 2 s).card ≤
      ∑ a : ↥A, let m := pairCompletionProduct P s (a : ℕ)
        if m = 0 then 2 * (P.coeff 2).natAbs + 1 else (Taskdda5bdAux.sdiv m).card ^ 2 := by
  classical
  let T := disjointTailFiber P A 2 s
  have hMaps : ∀ z ∈ T, z.1 0 ∈ (univ : Finset ↥A) := fun _ _ => mem_univ _
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise hMaps]
  apply sum_le_sum
  intro a _
  let Z := T.filter (fun z => z.1 0 = a)
  let k : ℤ := s.1 - (a : ℕ)
  let m := pairCompletionProduct P s (a : ℕ)
  let c (z : (Fin 2 → ↥A) × (Fin 2 → ↥A)) : ℤ := (z.2 0 : ℕ)
  let e (z : (Fin 2 → ↥A) × (Fin 2 → ↥A)) : ℤ := (z.2 1 : ℕ)
  have hData (z) (hz : z ∈ Z) : z.1 0 = a ∧ ((z.1 1 : ℕ) : ℤ) = c z + e z + k ∧
      (c z + k) * (e z + k) * (3 * P.coeff 3 * (c z + e z) + 2 * P.coeff 2) = m := by
    obtain ⟨hz, hza⟩ := mem_filter.mp hz
    have hs := (mem_filter.mp (mem_filter.mp hz).1).2
    have hl := congrArg Prod.fst hs
    have hp := congrArg Prod.snd hs
    simp only [Prod.fst_add, Prod.snd_add, linearSum, polynomialSum,
      Fin.sum_univ_two, hza] at hl hp
    have hb : ((z.1 1 : ℕ) : ℤ) = c z + e z + k := by dsimp [c, e, k]; omega
    change P.eval ((a : ℕ) : ℤ) + P.eval ((z.1 1 : ℕ) : ℤ) =
      P.eval (c z) + P.eval (e z) + s.2 at hp
    rw [hb] at hp
    refine ⟨hza, hb, ?_⟩
    have hk : (a : ℤ) - s.1 = -k := by dsimp [k]; ring
    dsimp only [m, pairCompletionProduct]
    rw [hk]
    calc
      _ = P.eval (c z + e z + k) - P.eval (c z) - P.eval (e z) + P.eval (-k) := by
        simp only [cubic_eval_expansion P hP]
        ring
      _ = _ := by linarith only [hp]
  have hInj (z w) (hz : z ∈ Z) (hw : w ∈ Z) (hc : c z = c w) (he : e z = e w) : z = w := by
    have ⟨hz0, hz1, _⟩ := hData z hz
    have ⟨hw0, hw1, _⟩ := hData w hw
    have h0 : z.2 0 = w.2 0 := Subtype.ext (Int.ofNat_inj.mp hc)
    have h1 : z.2 1 = w.2 1 := Subtype.ext (Int.ofNat_inj.mp he)
    have hb : z.1 1 = w.1 1 := Subtype.ext (Int.ofNat_inj.mp
      (hz1.trans (by rw [hc, he, ← hw1])))
    apply Prod.ext <;> funext i <;> fin_cases i
    exacts [hz0.trans hw0.symm, hb, h0, h1]
  change Z.card ≤ if m = 0 then _ else _
  split_ifs with hm
  · have hSum (z) (hz : z ∈ Z) : 3 * P.coeff 3 * (c z + e z) + 2 * P.coeff 2 = 0 := by
      have ⟨_, hb, hp⟩ := hData z hz
      rw [hm] at hp
      have hNot := (mem_filter.mp (mem_filter.mp hz).1).2
      have hck : c z + k ≠ 0 := by
        intro h
        exact hNot 1 1 (Subtype.ext (by
          have : ((z.1 1 : ℕ) : ℤ) = e z := by omega
          exact Int.ofNat_inj.mp this))
      have hek : e z + k ≠ 0 := by
        intro h
        exact hNot 1 0 (Subtype.ext (by
          have : ((z.1 1 : ℕ) : ℤ) = c z := by omega
          exact Int.ofNat_inj.mp this))
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hck hek)
    have hl : 3 * P.coeff 3 ≠ 0 := mul_ne_zero (by decide) (CubicDefect.leading_ne_zero P hP)
    rw [← card_range (2 * (P.coeff 2).natAbs + 1)]
    apply card_le_card_of_injOn (fun z => (z.2 0 : ℕ))
    · intro z hz
      have he : 3 * P.coeff 3 * (c z + e z) = -(2 * P.coeff 2) := by
        linarith only [hSum z hz]
      have habs := congrArg Int.natAbs he
      change (3 * P.coeff 3 * (((z.2 0 : ℕ) : ℤ) + (z.2 1 : ℕ))).natAbs = _ at habs
      have hthree : (3 : ℤ).natAbs = 3 := rfl
      have htwo : (2 : ℤ).natAbs = 2 := rfl
      simp only [Int.natAbs_mul, Int.natAbs_neg, hthree, htwo,
        ← Nat.cast_add, Int.natAbs_natCast] at habs
      have hn := Int.natAbs_pos.mpr hl
      have hle := Nat.le_mul_of_pos_left ((z.2 0 : ℕ) + (z.2 1 : ℕ)) hn
      rw [Int.natAbs_mul, hthree] at hle
      exact mem_range.mpr (show (z.2 0 : ℕ) < 2 * (P.coeff 2).natAbs + 1 by omega)
    · intro z hz w hw he
      have hc : c z = c w := congrArg Int.ofNat he
      have hs : c z + e z = c w + e w := mul_left_cancel₀ hl (by
        linarith only [hSum z hz, hSum w hw])
      exact hInj z w hz hw hc (by omega)
  · rw [sq, ← card_product]
    apply card_le_card_of_injOn (fun z => (c z + k, e z + k))
    · intro z hz
      have hp := (hData z hz).2.2
      refine mem_product.mpr ⟨Taskdda5bdAux.mem_sdiv hm ?_, Taskdda5bdAux.mem_sdiv hm ?_⟩
      · exact ⟨(e z + k) * (3 * P.coeff 3 * (c z + e z) + 2 * P.coeff 2), by change m = _; rw [← hp]; ring⟩
      · exact ⟨(c z + k) * (3 * P.coeff 3 * (c z + e z) + 2 * P.coeff 2), by change m = _; rw [← hp]; ring⟩
    · intro z hz w hw he
      exact hInj z w hz hw (add_right_cancel (congrArg Prod.fst he))
        (add_right_cancel (congrArg Prod.snd he))

/-- The pointwise bound obtained by erasing one pair and fixing one surviving coordinate. -/
theorem singleCancellationCorrelation_le_divisors
    (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℕ) (s : ℤ × ℤ) :
    singleCancellationCorrelation P A s ≤ 9 * A.card *
      ∑ a : ↥A, let m := pairCompletionProduct P s (a : ℕ)
        if m = 0 then 2 * (P.coeff 2).natAbs + 1 else (Taskdda5bdAux.sdiv m).card ^ 2 :=
  (singleCancellationCorrelation_le P A s).trans
    (Nat.mul_le_mul_left _ (disjointPairFiber_le_divisors P hP s))

private theorem defectShift_anchor (P : Polynomial ℤ) {A : Finset ℕ}
    {S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))} {d : ℤ} {s : ℤ × ℤ}
    (hs : s ∈ defectShifts P S d) : ∃ a : ↥A × ↥A, tailShift P (a, d) = s := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
  have hd := mem_singleton.mp (mem_filter.mp hz).2
  exact ⟨(firstPairAndDefect z).1, by rw [← hd]⟩

theorem defectShifts_card_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (d : ℤ) :
    (defectShifts P S d).card ≤ A.card ^ 2 := by
  let U := (univ : Finset (↥A × ↥A))
  have hSub : defectShifts P S d ⊆ U.image (fun q => tailShift P (q, d)) := by
    intro s hs
    obtain ⟨q, hq⟩ := defectShift_anchor P hs
    exact mem_image.mpr ⟨q, mem_univ _, hq⟩
  have hU : U.card = A.card ^ 2 := by simp [U, pow_two]
  exact (card_le_card hSub).trans (card_image_le.trans_eq hU)

def linearDefectSupport (A : Finset ℕ) (k : ℕ) : Finset ℤ :=
  (univ : Finset ((Fin k → ↥A) × (Fin k → ↥A))).image
    (fun z => linearSum z.1 - linearSum z.2)

/-- A shift surviving the erasure of a common pair at a defect has a
three-coordinate realization of that defect. -/
theorem defect_mem_linearDefectSupport_of_disjointPair (P : Polynomial ℤ) {A : Finset ℕ}
    {S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))} {d : ℤ} {s : ℤ × ℤ}
    (hs : s ∈ defectShifts P S d) (hq : 0 < (disjointTailFiber P A 2 s).card) :
    d ∈ linearDefectSupport A 3 := by
  obtain ⟨a, ha⟩ := defectShift_anchor P hs
  obtain ⟨z, hz⟩ := card_pos.mp hq
  have hlin := congrArg Prod.fst (mem_filter.mp (mem_filter.mp hz).1).2
  have hAnchor := congrArg Prod.fst ha
  have hCons (b : ↥A) (v : Fin 2 → ↥A) :
      linearSum (Fin.cons b v) = ((b : ℕ) : ℤ) + linearSum v := by
    unfold linearSum
    rw [Fin.sum_univ_succ]
    rfl
  refine mem_image.mpr ⟨(Fin.cons a.1 z.1, Fin.cons a.2 z.2), mem_univ _, ?_⟩
  change linearSum (Fin.cons a.1 z.1) - linearSum (Fin.cons a.2 z.2) = d
  rw [hCons, hCons]
  dsimp [tailShift] at hAnchor
  change linearSum z.1 = linearSum z.2 + s.1 at hlin
  linarith only [hlin, hAnchor]

def polynomialCollisionCount (P : Polynomial ℤ) (A : Finset ℕ) (k : ℕ) : ℕ :=
  ((univ : Finset ((Fin k → ↥A) × (Fin k → ↥A))).filter
    fun z => polynomialSum P z.1 = polynomialSum P z.2).card

theorem polynomialCollisionCount_four_le_difference (P : Polynomial ℤ)
    (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (polynomialCollisionCount P A 4 : ℝ) ≤ C * (M : ℝ) ^ η *
        (GoldbachCubicDifferenceSupport.supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card *
          (A.card : ℝ) ^ 4 := by
  obtain ⟨C, hC, hBound⟩ := GoldbachCubicDifferenceSupport.full_count_le_difference P hP η hη
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  refine le_trans (Nat.cast_le.mpr ?_) (hBound M hM A hA)
  unfold polynomialCollisionCount
  apply card_le_card_of_injOn (fun z => ((fun i => (z.1 i : ℕ)), (fun i => (z.2 i : ℕ))))
  · intro z hz
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => (z.1 i).property),
        Fintype.mem_piFinset.mpr (fun i => (z.2 i).property)⟩,
      (mem_filter.mp (mem_coe.mp hz)).2⟩)
  · intro z _ w _ h
    apply Prod.ext <;> funext i <;> apply Subtype.ext
    · exact congrArg (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => p.1 i) h
    · exact congrArg (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => p.2 i) h

/-- Choosing one anchor for each defect and shift gives an injection into
polynomial collisions with one more coordinate per row. -/
private theorem sum_defectTailFibers_le_filter (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (D : Finset ℤ) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ D, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      (disjointTailFiber P A k s).card) ≤
      (((univ : Finset ((Fin (k + 1) → ↥A) × (Fin (k + 1) → ↥A))).filter
        (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
        (fun z => linearSum z.1 - linearSum z.2 ∈ D)).card := by
  classical
  let U := D.sigma fun d =>
    ((defectShifts P S d).filter (fun s => s.2 ≠ 0)).sigma (disjointTailFiber P A k)
  let anchor (x : Σ _ : ℤ, Σ _ : ℤ × ℤ, (Fin k → ↥A) × (Fin k → ↥A)) :=
    if h : x.2.1 ∈ defectShifts P S x.1 then
      (defectShift_anchor P h).choose else (x.2.2.1 ⟨0, hk⟩, x.2.2.2 ⟨0, hk⟩)
  have hAnchor (x) (hx : x ∈ U) : tailShift P (anchor x, x.1) = x.2.1 := by
    have hs := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).1).1
    simp only [anchor, dite_eq_left hs]
    exact (defectShift_anchor P hs).choose_spec
  have hTail (x) (hx : x ∈ U) :
      (linearSum x.2.2.1, polynomialSum P x.2.2.1) =
        (linearSum x.2.2.2, polynomialSum P x.2.2.2) + x.2.1 :=
    (mem_filter.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).1).2
  let extend (x : Σ _ : ℤ, Σ _ : ℤ × ℤ, (Fin k → ↥A) × (Fin k → ↥A)) :
      (Fin (k + 1) → ↥A) × (Fin (k + 1) → ↥A) :=
    (Fin.cons (anchor x).1 x.2.2.1, Fin.cons (anchor x).2 x.2.2.2)
  have hCount : U.card ≤
      (((univ : Finset ((Fin (k + 1) → ↥A) × (Fin (k + 1) → ↥A))).filter
        (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
        (fun z => linearSum z.1 - linearSum z.2 ∈ D)).card := by
    apply card_le_card_of_injOn extend
    · intro x hx
      have hp := congrArg Prod.snd (hTail x hx)
      have ha := congrArg Prod.snd (hAnchor x hx)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩)
      · simp only [extend, polynomialSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        dsimp [tailShift, pairWeightDifference] at ha
        simp only [Prod.snd_add, polynomialSum] at hp
        linarith only [ha, hp]
      · have hl := congrArg Prod.fst (hTail x hx)
        have ha := congrArg Prod.fst (hAnchor x hx)
        simp only [Prod.fst_add] at hl
        dsimp only [tailShift] at ha
        have hd : linearSum (extend x).1 - linearSum (extend x).2 = x.1 := by
          simp only [extend, linearSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          simp only [linearSum] at hl
          linarith only [hl, ha]
        simpa only [hd] using (mem_sigma.mp (mem_coe.mp hx)).1
    · rintro ⟨d, s, v⟩ hx ⟨e, t, w⟩ hy he
      have ha : anchor ⟨d, s, v⟩ = anchor ⟨e, t, w⟩ :=
        Prod.ext (congrArg (fun z => z.1 0) he) (congrArg (fun z => z.2 0) he)
      have hv : v = w := Prod.ext
        (funext fun i => congrArg (fun z => z.1 i.succ) he)
        (funext fun i => congrArg (fun z => z.2 i.succ) he)
      subst w
      have hs : s = t := add_left_cancel ((hTail _ hx).symm.trans (hTail _ hy))
      subst t
      have hd := congrArg Prod.fst ((hAnchor _ hx).trans (hAnchor _ hy).symm)
      dsimp only [tailShift, Sigma.fst] at hd
      rw [ha] at hd
      have : d = e := by linarith only [hd]
      subst e
      rfl
  simpa only [U, card_sigma] using hCount

private theorem sum_defectTailFibers_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      (disjointTailFiber P A k s).card) ≤ polynomialCollisionCount P A (k + 1) :=
  (sum_defectTailFibers_le_filter P S (defects S) k hk).trans (card_filter_le _ _)

theorem singleCancellation_nonzero_sum_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    (∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      singleCancellationCorrelation P A s) ≤ 9 * A.card * polynomialCollisionCount P A 3 := by
  refine (sum_le_sum fun d _ => sum_le_sum fun s _ =>
    singleCancellationCorrelation_le P A s).trans ?_
  simp only [← mul_sum]
  exact Nat.mul_le_mul_left _ (sum_defectTailFibers_le P S 2 (by decide))

theorem disjointTail_nonzero_sum_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    (∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      disjointTailCorrelation P A s) ≤ polynomialCollisionCount P A 4 :=
  sum_defectTailFibers_le P S 3 (by decide)


/-- Sum of the shift norms restricted to nonzero polynomial differences. -/
noncomputable def nonzeroDefectRootSum {A : Finset ℕ} (P : Polynomial ℤ)
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (r : ℤ × ℤ → ℕ) : ℝ :=
  ∑ d ∈ defects S, Real.sqrt
    (∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ) ^ 2)

private theorem nonzeroDefectRootSum_le_sum {A : Finset ℕ} (P : Polynomial ℤ)
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (r : ℤ × ℤ → ℕ) :
    nonzeroDefectRootSum P S r ≤
      ∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ) := by
  apply sum_le_sum
  intro d _
  exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _),
    sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)⟩

private theorem nonzeroDefectRootSum_le_sqrt_card_mul_energy {A : Finset ℕ}
    (P : Polynomial ℤ) (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)))
    (r : ℤ × ℤ → ℕ) (D : Finset ℤ)
    (hSupport : ∀ d ∈ defects S,
      ∀ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), r s ≠ 0 → d ∈ D) :
    nonzeroDefectRootSum P S r ≤ Real.sqrt
      ((D.card : ℝ) * ∑ d ∈ defects S,
        ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ) ^ 2) := by
  let T d := (defectShifts P S d).filter (fun s => s.2 ≠ 0)
  let E d := ∑ s ∈ T d, (r s : ℝ) ^ 2
  let D' := (defects S).filter (· ∈ D)
  have hE (d : ℤ) : 0 ≤ E d := sum_nonneg fun _ _ => sq_nonneg _
  have hSub : D' ⊆ defects S := filter_subset _ _
  have hSum : nonzeroDefectRootSum P S r = ∑ d ∈ D', Real.sqrt (E d) := by
    change (∑ d ∈ defects S, Real.sqrt (E d)) = _
    symm
    apply sum_subset hSub
    intro d hd hNot
    have hZero : E d = 0 := sum_eq_zero fun s hs => by
      have hz : r s = 0 := by
        by_contra hn
        exact hNot (mem_filter.mpr ⟨hd, hSupport d hd s hs hn⟩)
      simp [hz]
    rw [hZero, Real.sqrt_zero]
  rw [hSum]
  calc
    _ = ∑ d ∈ D', (1 : ℝ) * Real.sqrt (E d) := by simp
    _ ≤ Real.sqrt (∑ _ ∈ D', (1 : ℝ) ^ 2) *
        Real.sqrt (∑ d ∈ D', (Real.sqrt (E d)) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt ((D'.card : ℝ) * ∑ d ∈ D', E d) := by
      simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hE _)]
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hSub fun d _ _ => hE d)
        (sum_nonneg fun d _ => hE d) (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr (card_le_card fun d hd => (mem_filter.mp hd).2)

/-- The remaining square-root estimate uses the sum of the weights and
their pointwise bound. -/
theorem nonzeroDefectRootSum_le_of_pointwise {A : Finset ℕ} (P : Polynomial ℤ)
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (r : ℤ × ℤ → ℕ)
    {B : ℝ}
    (hr : ∀ d ∈ defects S, ∀ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ) ≤ B) :
    nonzeroDefectRootSum P S r ≤ Real.sqrt ((defects S).card * B *
      ∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ)) := by
  let T d := (defectShifts P S d).filter (fun s => s.2 ≠ 0)
  let E d := ∑ s ∈ T d, (r s : ℝ) ^ 2
  calc
    nonzeroDefectRootSum P S r = ∑ d ∈ defects S, (1 : ℝ) * Real.sqrt (E d) := by
      simp only [one_mul]
      rfl
    _ ≤ Real.sqrt (∑ _ ∈ defects S, (1 : ℝ) ^ 2) *
        Real.sqrt (∑ d ∈ defects S, (Real.sqrt (E d)) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt ((defects S).card * ∑ d ∈ defects S, E d) := by
      have hE (d : ℤ) : 0 ≤ E d := sum_nonneg (fun _ _ => sq_nonneg _)
      simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hE _)]
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      change E d ≤ B * ∑ s ∈ T d, (r s : ℝ)
      rw [mul_sum]
      exact sum_le_sum fun s hs => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hr d hd s hs) (Nat.cast_nonneg _)

theorem singleCancellation_nonzero_root_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
      9 * (A.card : ℝ) * polynomialCollisionCount P A 3 :=
  (nonzeroDefectRootSum_le_sum P S _).trans (by exact_mod_cast singleCancellation_nonzero_sum_le P S)

/-- Three-coordinate polynomial collisions that remain disjoint after the
anchor is restored and have nonzero linear defect. -/
def disjointTripleDefectCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2 ∧
      (∀ i j, z.1 i ≠ z.2 j) ∧ linearSum z.1 ≠ linearSum z.2)).card

private theorem sharedTripleCollisionCount_le (P : Polynomial ℤ) (A : Finset ℕ) :
    ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
      (fun z => polynomialSum P z.1 = polynomialSum P z.2 ∧
        ∃ i j, z.1 i = z.2 j)).card ≤ 9 * A.card * polynomialCollisionCount P A 2 := by
  classical
  let T := (univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2 ∧ ∃ i j, z.1 i = z.2 j)
  let V := (univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  let insert (x : (Fin 3 × Fin 3) × (↥A × ((Fin 2 → ↥A) × (Fin 2 → ↥A)))) :
      (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (x.1.1.insertNth x.2.1 x.2.2.1, x.1.2.insertNth x.2.1 x.2.2.2)
  have hCount : T.card ≤ ((univ : Finset (Fin 3 × Fin 3)) ×ˢ
      ((univ : Finset ↥A) ×ˢ V)).card := by
    apply card_le_card_of_surjOn insert
    intro z hz
    obtain ⟨_, hWeight, i, j, hij⟩ := mem_filter.mp (mem_coe.mp hz)
    let w := removeTailMatch z i j
    have hw : w ∈ V := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [polynomialSum] at hWeight ⊢
      rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, hij] at hWeight
      exact add_left_cancel hWeight
    refine ⟨((i, j), z.1 i, w), by simp [hw], ?_⟩
    change (i.insertNth (z.1 i) (i.removeNth z.1), j.insertNth (z.1 i) (j.removeNth z.2)) = z
    rw [hij]
    exact Prod.ext (by simpa only [← hij] using Fin.insertNth_self_removeNth i z.1)
      (Fin.insertNth_self_removeNth j z.2)
  simpa [card_product, T, V, polynomialCollisionCount, mul_assoc] using hCount

/-- The part of the single-cancellation estimate arising from a common
coordinate after reinserting the anchor is controlled by the fourth moment. -/
theorem singleCancellation_nonzero_root_le_of_disjoint_triples (P : Polynomial ℤ)
    {A : Finset ℕ} (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)))
    (hDefect : ∀ z ∈ S, (firstPairAndDefect z).2 ≠ 0) :
    nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
      9 * (A.card : ℝ) * (disjointTripleDefectCount P A +
        9 * (A.card : ℝ) * polynomialCollisionCount P A 2) := by
  classical
  let T := (univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  let disjoint (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) := ∀ i j, z.1 i ≠ z.2 j
  let U := T.filter (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)
  have hU : U.card ≤ disjointTripleDefectCount P A + 9 * A.card * polynomialCollisionCount P A 2 := by
    rw [← card_filter_add_card_filter_not (s := U) disjoint]
    apply Nat.add_le_add
    · apply card_le_card
      intro z hz
      obtain ⟨hz, hDisj⟩ := mem_filter.mp hz
      obtain ⟨hz, hd⟩ := mem_filter.mp hz
      obtain ⟨w, hw, he⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2, hDisj,
        sub_ne_zero.mp (he ▸ hDefect w hw)⟩
    · refine le_trans (card_le_card ?_) (sharedTripleCollisionCount_le P A)
      intro z hz
      obtain ⟨hz, hn⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hz).1).2, ?_⟩
      simpa only [disjoint, not_forall, not_not] using hn
  have hSum := sum_defectTailFibers_le_filter P S (defects S) 2 (by decide)
  have hCount : (∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      singleCancellationCorrelation P A s) ≤ 9 * A.card *
        (disjointTripleDefectCount P A + 9 * A.card * polynomialCollisionCount P A 2) := by
    refine (sum_le_sum fun d _ => sum_le_sum fun s _ =>
      singleCancellationCorrelation_le P A s).trans ?_
    simp only [← mul_sum]
    exact Nat.mul_le_mul_left _ (hSum.trans hU)
  exact (nonzeroDefectRootSum_le_sum P S _).trans (by exact_mod_cast hCount)

private theorem polynomialCollisionCount_two_le_pairWeightEnergy (P : Polynomial ℤ)
    (A : Finset ℕ) : polynomialCollisionCount P A 2 ≤ pairWeightEnergy P A := by
  classical
  unfold polynomialCollisionCount pairWeightEnergy
  apply card_le_card_of_injOn (fun z : (Fin 2 → ↥A) × (Fin 2 → ↥A) =>
    ((z.2 1, z.1 0), (z.1 1, z.2 0)))
  · intro z hz
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have h := (mem_filter.mp (mem_coe.mp hz)).2
    simp only [polynomialSum, Fin.sum_univ_two] at h
    simp only [pairWeightDifference]
    omega
  · intro z _ w _ h
    apply Prod.ext <;> funext i <;> fin_cases i
    exacts [congrArg (fun p => p.1.2) h, congrArg (fun p => p.2.1) h,
      congrArg (fun p => p.2.2) h, congrArg (fun p => p.1.1) h]

theorem singleCancellation_nonzero_root_le_with_fourth_moment (P : Polynomial ℤ)
    (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))),
        (∀ z ∈ S, (firstPairAndDefect z).2 ≠ 0) →
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          9 * (A.card : ℝ) * disjointTripleDefectCount P A +
            C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
  obtain ⟨C, hC, hFourth⟩ := pairWeightEnergy_le P hP η hη
  refine ⟨81 * C, by positivity, ?_⟩
  intro M hM A hA S hS
  have hPair : (polynomialCollisionCount P A 2 : ℝ) ≤
      C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (polynomialCollisionCount_two_le_pairWeightEnergy P A)).trans
      (hFourth M hM A hA)
  calc
    _ ≤ 9 * (A.card : ℝ) * (disjointTripleDefectCount P A +
        9 * (A.card : ℝ) * polynomialCollisionCount P A 2) :=
      singleCancellation_nonzero_root_le_of_disjoint_triples P S hS
    _ ≤ 9 * (A.card : ℝ) * (disjointTripleDefectCount P A +
        9 * (A.card : ℝ) * (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

theorem disjointTail_nonzero_root_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    nonzeroDefectRootSum P S (disjointTailCorrelation P A) ≤ polynomialCollisionCount P A 4 :=
  (nonzeroDefectRootSum_le_sum P S _).trans (by exact_mod_cast disjointTail_nonzero_sum_le P S)

/-- Apply the pointwise estimate to the two-coordinate fiber before restoring
the cancelled pair. -/
theorem singleCancellation_nonzero_root_le_of_disjointPair_bound
    (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) {B : ℝ}
    (hB : ∀ s : ℤ × ℤ, ((disjointTailFiber P A 2 s).card : ℝ) ≤ B) :
    nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
      9 * (A.card : ℝ) * Real.sqrt ((defects S).card * B * polynomialCollisionCount P A 3) := by
  let Q (s : ℤ × ℤ) := (disjointTailFiber P A 2 s).card
  let c : ℝ := 9 * (A.card : ℝ)
  have hc : 0 ≤ c := by positivity
  have hsum : (∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      (Q s : ℝ)) ≤ polynomialCollisionCount P A 3 := by
    exact_mod_cast sum_defectTailFibers_le P S 2 (by decide)
  calc
    _ ≤ c * nonzeroDefectRootSum P S Q := by
      unfold nonzeroDefectRootSum
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), mul_sum]
      apply Real.sqrt_le_sqrt
      refine sum_le_sum fun s _ => ?_
      rw [← mul_pow]
      have hs : (singleCancellationCorrelation P A s : ℝ) ≤ c * Q s := by
        dsimp [c, Q]
        exact_mod_cast singleCancellationCorrelation_le P A s
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine (nonzeroDefectRootSum_le_of_pointwise P S Q (fun _ _ s _ => hB s)).trans ?_
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg _) (by
        exact (Nat.cast_nonneg (Q (0, 0))).trans (hB (0, 0))))

theorem disjointTailCorrelation_le (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ × ℤ) :
    disjointTailCorrelation P A s ≤ tailCorrelation P A s :=
  card_filter_le _ _

private theorem sum_singlePairFibers_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    (∑ d ∈ defects S, ∑ s ∈ defectShifts P S d, (singlePairFiber P A s).card) ≤
      pairWeightEnergy P A := by
  classical
  let U := (defects S).sigma (fun d => (defectShifts P S d).sigma (singlePairFiber P A))
  let anchor (x : Σ _ : ℤ, Σ _ : ℤ × ℤ, ↥A × ↥A) : ↥A × ↥A :=
    if h : x.2.1 ∈ defectShifts P S x.1 then (defectShift_anchor P h).choose else x.2.2
  have hAnchor (x : Σ _ : ℤ, Σ _ : ℤ × ℤ, ↥A × ↥A) (hx : x ∈ U) :
      tailShift P (anchor x, x.1) = x.2.1 := by
    have hs := (mem_sigma.mp (mem_sigma.mp hx).2).1
    simp only [anchor, dite_eq_left hs]
    exact (defectShift_anchor P hs).choose_spec
  have hPair (x : Σ _ : ℤ, Σ _ : ℤ × ℤ, ↥A × ↥A) (hx : x ∈ U) :
      singlePairShift P x.2.2 = x.2.1 :=
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).2
  have hCount : U.card ≤ pairWeightEnergy P A := by
    unfold pairWeightEnergy
    apply card_le_card_of_injOn (fun x => (anchor x, x.2.2))
    · intro x hx
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
        congrArg Prod.snd ((hAnchor x hx).trans (hPair x hx).symm)⟩)
    · rintro ⟨d, s, q⟩ hx ⟨e, t, r⟩ hy h
      have hq : q = r := congrArg Prod.snd h
      subst r
      have hs : s = t := (hPair _ hx).symm.trans (hPair _ hy)
      subst t
      have ha := congrArg Prod.fst h
      have hd := congrArg Prod.fst ((hAnchor _ hx).trans (hAnchor _ hy).symm)
      dsimp only [tailShift, Sigma.fst, Sigma.snd] at ha hd
      rw [ha] at hd
      have : d = e := by linarith only [hd]
      subst e
      rfl
  simpa only [U, card_sigma] using hCount

/-- Double cancellations satisfy the singleton energy estimate on any support. -/
theorem doubleCancellation_singleton_energy_le (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    (∑ d ∈ defects S, Real.sqrt
      (∑ s ∈ defectShifts P S d, (doubleCancellationCorrelation P A s : ℝ) ^ 2)) ≤
      36 * (A.card : ℝ) ^ 2 * pairWeightEnergy P A := by
  classical
  have hCard (s : ℤ × ℤ) : (doubleCancellationCorrelation P A s : ℝ) ≤
      36 * (A.card : ℝ) ^ 2 * (singlePairFiber P A s).card := by
    have hNat : doubleCancellationCorrelation P A s ≤
        36 * A.card ^ 2 * (singlePairFiber P A s).card := by
      unfold doubleCancellationCorrelation doubleCancellationFiber
      refine card_image_le.trans (le_of_eq ?_)
      simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_perm,
        Fintype.card_fin]
      norm_num [Nat.factorial_succ]
      ring
    exact_mod_cast hNat
  calc
    _ ≤ ∑ d ∈ defects S, ∑ s ∈ defectShifts P S d, (doubleCancellationCorrelation P A s : ℝ) := by
      apply sum_le_sum
      intro d _
      exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _),
        sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)⟩
    _ ≤ ∑ d ∈ defects S, ∑ s ∈ defectShifts P S d,
        36 * (A.card : ℝ) ^ 2 * (singlePairFiber P A s).card := by
      exact sum_le_sum (fun _ _ => sum_le_sum (fun s _ => hCard s))
    _ ≤ _ := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast sum_singlePairFibers_le P S) (by positivity)

/-- The full singleton energy is controlled by the residual correlations and
the contribution of the tails with two cancellations. -/
theorem singleton_energy_le_residual_add (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    (∑ d ∈ defects S, Real.sqrt
      (∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) ^ 2)) ≤
      (∑ d ∈ defects S, Real.sqrt (∑ s ∈ defectShifts P S d,
        ((tailCorrelation P A s - doubleCancellationCorrelation P A s : ℕ) : ℝ) ^ 2)) +
        36 * (A.card : ℝ) ^ 2 * pairWeightEnergy P A := by
  let f (s : ℤ × ℤ) : ℝ := (tailCorrelation P A s - doubleCancellationCorrelation P A s : ℕ)
  let g (s : ℤ × ℤ) : ℝ := doubleCancellationCorrelation P A s
  have hSplit (s : ℤ × ℤ) : (tailCorrelation P A s : ℝ) = f s + g s := by
    dsimp only [f, g]
    rw [Nat.cast_sub (doubleCancellationCorrelation_le_tailCorrelation P A s), sub_add_cancel]
  have hTriangle (T : Finset (ℤ × ℤ)) :
      Real.sqrt (∑ s ∈ T, (f s + g s) ^ 2) ≤
        Real.sqrt (∑ s ∈ T, f s ^ 2) + Real.sqrt (∑ s ∈ T, g s ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ = (∑ s ∈ T, f s ^ 2) + 2 * (∑ s ∈ T, f s * g s) + (∑ s ∈ T, g s ^ 2) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro s _
        ring
      _ ≤ (∑ s ∈ T, f s ^ 2) +
          2 * (Real.sqrt (∑ s ∈ T, f s ^ 2) * Real.sqrt (∑ s ∈ T, g s ^ 2)) +
          (∑ s ∈ T, g s ^ 2) := by linarith only [Real.sum_mul_le_sqrt_mul_sqrt T f g]
      _ = _ := by
        rw [add_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        ring
  simp only [hSplit]
  calc
    _ ≤ ∑ d ∈ defects S, (Real.sqrt (∑ s ∈ defectShifts P S d, f s ^ 2) +
        Real.sqrt (∑ s ∈ defectShifts P S d, g s ^ 2)) := sum_le_sum fun d _ => hTriangle _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add_right (doubleCancellation_singleton_energy_le P S) _

/-- Each actual defect gets its own layer. Its term uses exactly the shifts at that defect. -/
theorem singleton_defect_cover (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    ∃ L : Finset (Finset ℤ),
      (∀ z ∈ S, ∃ I ∈ L, (firstPairAndDefect z).2 ∈ I) ∧
      defectLayerRootSum P S L =
        ∑ d ∈ defects S, Real.sqrt
          (∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) ^ 2) := by
  refine ⟨(defects S).image (fun d => {d}), ?_, ?_⟩
  · intro z hz
    exact ⟨{(firstPairAndDefect z).2}, mem_image_of_mem _ (mem_image_of_mem _ hz),
      mem_singleton_self _⟩
  · unfold defectLayerRootSum
    rw [sum_image (fun _ _ _ _ h => singleton_inj.mp h)]
    apply sum_congr rfl
    intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    have hD : ((defectLayer S {(firstPairAndDefect z).2}).image firstPairAndDefect).image
        Prod.snd = {(firstPairAndDefect z).2} := by
      rw [image_image]
      ext e
      simp only [mem_image, mem_singleton, Function.comp_apply, defectLayer, mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩
        exact hw
      · rintro rfl
        exact ⟨z, ⟨hz, rfl⟩, rfl⟩
    dsimp only
    rw [hD]
    simp [defectShifts]

/-- Sharing shifts among many defects is the only possible gain over singletons.
The hypothesis bounds the number of actual defects at each shift. -/
theorem singleton_energy_le_cover (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (L : Finset (Finset ℤ)) (r : ℕ)
    (hCover : ∀ z ∈ S, ∃ I ∈ L, (firstPairAndDefect z).2 ∈ I)
    (hDegree : ∀ s, ((defects S).filter (fun d => s ∈ defectShifts P S d)).card ≤ r) :
    (∑ d ∈ defects S, Real.sqrt
      (∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) ^ 2)) ≤
        Real.sqrt r * defectLayerRootSum P S L := by
  classical
  let E (d : ℤ) : ℝ := ∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) ^ 2
  let C (I : Finset ℤ) := ((defectLayer S I).image firstPairAndDefect).image Prod.snd
  have hC (I : Finset ℤ) : C I = (defects S).filter (· ∈ I) := by
    dsimp [C, defects, defectLayer]
    rw [image_image]
    ext d
    simp only [mem_image, mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨z, ⟨hz, hI⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hI⟩
    · rintro ⟨⟨z, hz, rfl⟩, hI⟩
      exact ⟨z, ⟨hz, hI⟩, rfl⟩
  have hSub : defects S ⊆ L.biUnion C := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    obtain ⟨I, hI, hzI⟩ := hCover z hz
    exact mem_biUnion.mpr ⟨I, hI, by rw [hC]; exact mem_filter.mpr ⟨hd, hzI⟩⟩
  have hLayer (I : Finset ℤ) :
      ∑ d ∈ C I, Real.sqrt (E d) ≤ Real.sqrt r *
        Real.sqrt ((C I).card *
          ∑ s ∈ ((defectLayer S I).image firstPairAndDefect).image (tailShift P),
            (tailCorrelation P A s : ℝ) ^ 2) := by
    let T := ((defectLayer S I).image firstPairAndDefect).image (tailShift P)
    let w (s : ℤ × ℤ) : ℝ := (tailCorrelation P A s : ℝ) ^ 2
    have hShift (d : ℤ) (hd : d ∈ C I) : defectShifts P S d ⊆ T := by
      have hdI := (mem_filter.mp (hC I ▸ hd)).2
      apply image_subset_image
      apply image_subset_image
      intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, (mem_singleton.mp he).symm ▸ hdI⟩
    have hEnergy : ∑ d ∈ C I, E d ≤ (r : ℝ) * ∑ s ∈ T, w s := by
      calc
        _ = ∑ d ∈ C I, ∑ s ∈ T, if s ∈ defectShifts P S d then w s else 0 := by
          apply sum_congr rfl
          intro d hd
          have hFilter : T.filter (· ∈ defectShifts P S d) = defectShifts P S d := by
            ext s
            exact mem_filter.trans ⟨And.right, fun hs => ⟨hShift d hd hs, hs⟩⟩
          rw [← sum_filter, hFilter]
        _ = ∑ s ∈ T, ((C I).filter (fun d => s ∈ defectShifts P S d)).card * w s := by
          rw [sum_comm]
          simp only [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_sum]
          apply sum_le_sum
          intro s _
          have hD : ((C I).filter (fun d => s ∈ defectShifts P S d)).card ≤ r :=
            (card_le_card (filter_subset_filter _ (by rw [hC]; exact filter_subset _ _))).trans
              (hDegree s)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (sq_nonneg _)
    have hSum := sum_mul_sq_le_sq_mul_sq (C I) (fun _ => (1 : ℝ))
      (fun d => Real.sqrt (E d))
    have hSq (d : ℤ) : Real.sqrt (E d) ^ 2 = E d :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
      hSq] at hSum
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    calc
      _ ≤ (C I).card * ∑ d ∈ C I, E d := hSum
      _ ≤ (C I).card * ((r : ℝ) * ∑ s ∈ T, w s) :=
        mul_le_mul_of_nonneg_left hEnergy (Nat.cast_nonneg _)
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (by positivity)]
        ring
  have hUnion (F : Finset (Finset ℤ)) :
      ∑ d ∈ F.biUnion C, Real.sqrt (E d) ≤ ∑ I ∈ F, ∑ d ∈ C I, Real.sqrt (E d) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert I F hIF ih =>
      rw [biUnion_insert, sum_insert hIF]
      calc
        _ ≤ (∑ d ∈ C I, Real.sqrt (E d)) + ∑ d ∈ F.biUnion C, Real.sqrt (E d) := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        _ ≤ _ := add_le_add_right ih _
  calc
    _ ≤ ∑ d ∈ L.biUnion C, Real.sqrt (E d) :=
      sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Real.sqrt_nonneg _
    _ ≤ ∑ I ∈ L, ∑ d ∈ C I, Real.sqrt (E d) := hUnion L
    _ ≤ _ := by
      unfold defectLayerRootSum
      rw [mul_sum]
      exact sum_le_sum (fun I _ => hLayer I)

theorem card_le_of_defect_cover_budget (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (L : Finset (Finset ℤ))
        (B : ℝ),
        (∀ z ∈ S, polynomialSum P z.1 = polynomialSum P z.2) →
        (∀ z ∈ S, ∃ I ∈ L, (firstPairAndDefect z).2 ∈ I) →
        defectLayerRootSum P S L ≤ B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 →
        (S.card : ℝ) ≤ (C * B) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C, hC, hPair⟩ := pairWeightEnergy_le P hP.ge ε hε
  refine ⟨Real.sqrt C, Real.sqrt_pos_of_pos hC, ?_⟩
  intro M hM A hA S L B hS hCover hBudget
  have hSub : S ⊆ L.biUnion (defectLayer S) := by
    intro z hz
    obtain ⟨I, hI, hd⟩ := hCover z hz
    exact mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hz, hd⟩⟩
  have hCard : (S.card : ℝ) ≤ ∑ I ∈ L, ((defectLayer S I).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_biUnion_le (s := L) (t := defectLayer S))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hPower : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos]
    congr 1
    ring
  let Q := Real.sqrt C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPairQ : (pairWeightEnergy P A : ℝ) ≤ Q ^ 2 := by
    calc
      _ ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := hPair M hM A hA
      _ = _ := by
        dsimp only [Q]
        simp only [mul_pow, Real.sq_sqrt hC.le]
        rw [← hPower]
        ring
  have hLayer (I : Finset ℤ) :
      let K := (defectLayer S I).image firstPairAndDefect
      ((defectLayer S I).card : ℝ) ≤ Q * Real.sqrt (((K.image Prod.snd).card : ℝ) *
        ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2) := by
    let T := defectLayer S I
    let K := T.image firstPairAndDefect
    let D := K.image Prod.snd
    let E : ℝ := (D.card : ℝ) * ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hD : ∀ k ∈ K, k.2 ∈ D := fun k hk => mem_image_of_mem Prod.snd hk
    have hT : ∀ z ∈ T, polynomialSum P z.1 = polynomialSum P z.2 ∧ firstPairAndDefect z ∈ K :=
      fun z hz => ⟨hS z (mem_filter.mp hz).1, mem_image_of_mem _ hz⟩
    change (T.card : ℝ) ≤ Q * Real.sqrt E
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hQ (Real.sqrt_nonneg _))).mp
    calc
      (T.card : ℝ) ^ 2 ≤ (D.card : ℝ) * (pairWeightEnergy P A : ℝ) *
          ∑ s ∈ K.image (tailShift P), (tailCorrelation P A s : ℝ) ^ 2 := by
        exact_mod_cast card_sq_le_defect_layer_energy P T K D hD hT
      _ = (pairWeightEnergy P A : ℝ) * E := by dsimp [E]; ring
      _ ≤ Q ^ 2 * E := mul_le_mul_of_nonneg_right hPairQ hE
      _ = (Q * Real.sqrt E) ^ 2 := by simp only [mul_pow, Real.sq_sqrt hE]
  calc
    _ ≤ ∑ I ∈ L, ((defectLayer S I).card : ℝ) := hCard
    _ ≤ Q * defectLayerRootSum P S L := by
      unfold defectLayerRootSum
      rw [mul_sum]
      exact sum_le_sum (fun I _ => hLayer I)
    _ ≤ Q * (B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hBudget hQ
    _ = _ := by
      dsimp [Q]
      rw [← hPower]
      ring

end GoldbachCubicSelectedPairs


namespace GoldbachCubicDifferenceSupport

open Finset

def FrozenStatement : Prop :=
    (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) →
    ∀ (x3 : ℝ), (0 : ℝ) < x3 →
   
    ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧
      ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 →
    ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) →
    have x11 : Finset (Fin (4 : ℕ) →
    ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8;
      let x12 : (Fin (4 : ℕ) →
    ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;
      have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};
      have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};
      have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;
      (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ) ∧ ∑ x17 : Fin (4 : ℕ), x16.1 x17 ≠ ∑ x17 : Fin (4 : ℕ), x16.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ))

-- child 1 zh: 小指数下，控制差集超过阈值且支撑大小介于稀疏阈值和平方根之间的冻结碰撞数。
-- child 1 en: For small exponents, bound the frozen collisions above the sparse threshold and at most square-root support size when the difference set exceeds its threshold.
-- child 2 zh: 小指数下，控制差集超过阈值且支撑大小介于平方根和稠密阈值之间的冻结碰撞数。
-- child 2 en: For small exponents, bound the frozen collisions above square-root support size and below the dense threshold when the difference set exceeds its threshold.

theorem frozen_of_middle_support
    (hSparseMiddle : ∀ (x1 : Polynomial ℤ), x1.natDegree = 3 →
      ∀ (x3 : ℝ), 0 < x3 → x3 ≤ 1 / 2 →
      ∃ x5 : ℝ, 0 < x5 ∧ ∀ (x6 : ℕ), 2 ≤ x6 →
      ∀ x8 ⊆ Finset.Icc 1 x6,
      (↑x6 : ℝ) ^ (x3 / 3) < (↑x8.card : ℝ) →
      (↑x6 : ℝ) ^ (3 * x3 / 4) < (↑x8.card : ℝ) →
      (↑x8.card : ℝ) < (↑x6 : ℝ) ^ (1 - 3 * x3 / 4) →
      (↑x6 : ℝ) ^ (3 * x3 / 4) * (↑x8.card : ℝ) <
        ((((x8.image (fun n : ℕ => (n : ℤ))) ×ˢ (x8.image (fun n : ℕ => (n : ℤ)))).image
          (fun p => p.1 - p.2)).card : ℝ) →
      (↑x8.card : ℝ) ≤ (↑x6 : ℝ) ^ (1 / 2 : ℝ) →
      have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8;
      let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;
      have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};
      have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};
      have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;
      (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ) ∧ ∑ x17 : Fin (4 : ℕ), x16.1 x17 ≠ ∑ x17 : Fin (4 : ℕ), x16.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ))
    (hDenseMiddle : ∀ (x1 : Polynomial ℤ), x1.natDegree = 3 →
      ∀ (x3 : ℝ), 0 < x3 → x3 ≤ 1 / 2 →
      ∃ x5 : ℝ, 0 < x5 ∧ ∀ (x6 : ℕ), 2 ≤ x6 →
      ∀ x8 ⊆ Finset.Icc 1 x6,
      (↑x6 : ℝ) ^ (x3 / 3) < (↑x8.card : ℝ) →
      (↑x6 : ℝ) ^ (3 * x3 / 4) < (↑x8.card : ℝ) →
      (↑x8.card : ℝ) < (↑x6 : ℝ) ^ (1 - 3 * x3 / 4) →
      (↑x6 : ℝ) ^ (3 * x3 / 4) * (↑x8.card : ℝ) <
        ((((x8.image (fun n : ℕ => (n : ℤ))) ×ˢ (x8.image (fun n : ℕ => (n : ℤ)))).image
          (fun p => p.1 - p.2)).card : ℝ) →
      (↑x6 : ℝ) ^ (1 / 2 : ℝ) < (↑x8.card : ℝ) →
      have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8;
      let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;
      have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};
      have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};
      have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;
      (↑{x16 ∈ x14 | (x15 x16).card = (8 : ℕ) ∧ ∑ x17 : Fin (4 : ℕ), x16.1 x17 ≠ ∑ x17 : Fin (4 : ℕ), x16.2 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) :
    FrozenStatement := by
  classical
  intro P hP ε hε
  have hP' : 3 ≤ P.natDegree := hP.ge
  by_cases hHalf : 1 / 2 < ε
  · obtain ⟨C, hC, hBound⟩ := filtered_count_le_fifth_of_half_lt P hP' ε hHalf
    refine ⟨C, hC, ?_⟩
    intro M hM A hA _ W wt disjointTerms clean indices
    apply hBound M hM A hA
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, heq, _⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, heq⟩
  have hSmall : ε ≤ 1 / 2 := le_of_not_gt hHalf
  have hQuarter : 0 < ε / 4 := by linarith
  obtain ⟨Cs, hCs, hs⟩ := hSparseMiddle P hP ε hε hSmall
  obtain ⟨Cd, hCd, hd⟩ := hDenseMiddle P hP ε hε hSmall
  obtain ⟨Ce, hCe, he⟩ := filtered_count_le_fifth_of_sparse_or_dense_support P hP' ε (ε / 4) hQuarter
  obtain ⟨Ca, hCa, ha⟩ := filtered_count_le_fifth_of_difference P hP' ε (ε / 4) hQuarter
  refine ⟨max (max Cs Cd) (max Ce Ca), by positivity, ?_⟩
  intro M hM A hA hAmin W wt disjointTerms clean indices
  let S := clean.filter (fun z => (indices z).card = 8 ∧ (∑ i, z.1 i) ≠ ∑ i, z.2 i)
  change (S.card : ℝ) ≤ _
  have hS : S ⊆ (W ×ˢ W).filter (fun z => wt z.1 = wt z.2) := by
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hz, heq, _⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, heq⟩
  have hSlack : ε - ε / 4 = 3 * ε / 4 := by ring
  have hRaise (C : ℝ) (hC : C ≤ max (max Cs Cd) (max Ce Ca))
      (h : (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) :
      (S.card : ℝ) ≤ max (max Cs Cd) (max Ce Ca) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    exact h.trans (by gcongr)
  by_cases hEnds : (A.card : ℝ) ≤ (M : ℝ) ^ (3 * ε / 4) ∨
      (M : ℝ) ^ (1 - 3 * ε / 4) ≤ (A.card : ℝ)
  · refine hRaise Ce ((le_max_left _ _).trans (le_max_right _ _)) ?_
    exact he M hM A hA (by simpa only [hSlack] using hEnds) S hS
  push Not at hEnds
  let B := A.image (fun n : ℕ => (n : ℤ))
  by_cases hDiff : ((supportDifferences B).card : ℝ) ≤
      (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ)
  · refine hRaise Ca ((le_max_right _ _).trans (le_max_right _ _)) ?_
    exact ha M hM A hA (by simpa only [hSlack] using hDiff) S hS
  have hDiff' := lt_of_not_ge hDiff
  rcases le_or_gt (A.card : ℝ) ((M : ℝ) ^ (1 / 2 : ℝ)) with hSize | hSize
  · exact hRaise Cs ((le_max_left _ _).trans (le_max_left _ _))
      (hs M hM A hA hAmin hEnds.1 hEnds.2 hDiff' hSize)
  · exact hRaise Cd ((le_max_right _ _).trans (le_max_left _ _))
      (hd M hM A hA hAmin hEnds.1 hEnds.2 hDiff' hSize)

open GoldbachCubicSelectedPairs

private def forgetSupport {A : Finset ℕ} (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
    (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
  (fun i => z.1 i, fun i => z.2 i)

noncomputable def frozenCollisions (P : Polynomial ℤ) (A : Finset ℕ) :
    Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)) := by
  classical
  exact univ.filter fun z =>
    let w := forgetSupport z
    polynomialSum P z.1 = polynomialSum P z.2 ∧
      (∀ ij : Fin 4 × Fin 4, w.1 ij.1 ≠ w.2 ij.2) ∧
      (∀ ij kl : Fin 4 × Fin 4, ij.1 ≠ ij.2 → kl.1 ≠ kl.2 →
        w.1 ij.1 + w.1 ij.2 ≠ w.2 kl.1 + w.2 kl.2 ∧
          w.1 ij.1 ^ 2 + w.1 ij.2 ^ 2 ≠ w.2 kl.1 ^ 2 + w.2 kl.2 ^ 2) ∧
      ((univ.image w.1) ∪ (univ.image w.2)).card = 8 ∧
      (∑ i, w.1 i) ≠ ∑ i, w.2 i


private theorem cubeGap_pair_eq (a b c e : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (ht : b - a = e - c) (ht0 : b - a ≠ 0)
    (hg : b ^ 3 - a ^ 3 = e ^ 3 - c ^ 3) : a = c ∧ b = e := by
  have hp : (b - a) * (3 * (a + b) ^ 2 + (b - a) ^ 2) =
      (e - c) * (3 * (c + e) ^ 2 + (e - c) ^ 2) := by
    calc
      _ = 4 * (b ^ 3 - a ^ 3) := by ring
      _ = 4 * (e ^ 3 - c ^ 3) := by rw [hg]
      _ = _ := by ring
  rw [← ht] at hp
  have hs := mul_left_cancel₀ ht0 hp
  have hz : (a + b - (c + e)) * (a + b + (c + e)) = 0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hz with h | h <;> constructor <;> omega

/-- Once the linear and cubic shift are fixed, a nonzero anchor gap is
determined by a signed divisor of the cubic shift. -/
theorem cube_defects_per_shift_le_signedDivisors {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (s : ℤ × ℤ) (hg : s.2 ≠ 0) :
    ((defects S).filter (fun d => s ∈ defectShifts (Polynomial.X ^ 3) S d)).card ≤
      (Taskdda5bdAux.sdiv s.2).card := by
  classical
  apply card_le_card_of_injOn (fun d : ℤ => s.1 - d)
  · intro d hd
    obtain ⟨⟨a, b⟩, hab⟩ := defectShift_anchor (Polynomial.X ^ 3) (mem_filter.mp (mem_coe.mp hd)).2
    have hlin : d - (a : ℕ) + (b : ℕ) = s.1 := congrArg Prod.fst hab
    have hcub : ((b : ℕ) : ℤ) ^ 3 - ((a : ℕ) : ℤ) ^ 3 = s.2 := by
      simpa [tailShift, pairWeightDifference] using congrArg Prod.snd hab
    refine mem_coe.mpr (Taskdda5bdAux.mem_sdiv hg ⟨((b : ℕ) : ℤ) ^ 2 +
      (b : ℕ) * ((a : ℕ) : ℤ) + ((a : ℕ) : ℤ) ^ 2, ?_⟩)
    have hgap : s.1 - d = ((b : ℕ) : ℤ) - (a : ℕ) := by omega
    dsimp only
    rw [hgap, ← hcub]
    ring
  · intro d _ e _ h
    change s.1 - d = s.1 - e at h
    omega

/-- Count the full energy by distinct shifts, retaining the signed-divisor
multiplicity of each nonzero cubic shift. -/
theorem cube_nonzero_defect_energy_le {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (w : ℤ × ℤ → ℝ)
    (hw : ∀ s, 0 ≤ w s) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let T d := (defectShifts P S d).filter (fun s => s.2 ≠ 0)
    (∑ d ∈ defects S, ∑ s ∈ T d, w s) ≤
      ∑ s ∈ (defects S).biUnion T, (Taskdda5bdAux.sdiv s.2).card * w s := by
  classical
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let T d := (defectShifts P S d).filter (fun s => s.2 ≠ 0)
  let U := (defects S).biUnion T
  change (∑ d ∈ defects S, ∑ s ∈ T d, w s) ≤
    ∑ s ∈ U, (Taskdda5bdAux.sdiv s.2).card * w s
  calc
    _ = ∑ d ∈ defects S, ∑ s ∈ U, if s ∈ T d then w s else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hT : U.filter (fun s => s ∈ T d) = T d := by
        ext s
        exact mem_filter.trans ⟨And.right, fun hs => ⟨mem_biUnion.mpr ⟨d, hd, hs⟩, hs⟩⟩
      rw [← sum_filter, hT]
    _ = ∑ s ∈ U, ((defects S).filter (fun d => s ∈ T d)).card * w s := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨d, _, hd⟩ := mem_biUnion.mp hs
      have hg : s.2 ≠ 0 := (mem_filter.mp hd).2
      have hCard := cube_defects_per_shift_le_signedDivisors S s hg
      have hT : ∀ e, s ∈ T e ↔ s ∈ defectShifts P S e := fun e => by simp [T, hg]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa only [hT] using hCard)) (hw s)

private theorem abs_sub_pow_three_le_abs_cube_sub (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b - a| ^ 3 ≤ |b ^ 3 - a ^ 3| := by
  have hOrdered (x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      |y - x| ^ 3 ≤ |y ^ 3 - x ^ 3| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h : 0 ≤ 3 * x * y * (y - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx) (hx.trans hxy)) (sub_nonneg.mpr hxy)
    calc
      (y - x) ^ 3 ≤ y ^ 3 - x ^ 3 := by nlinarith only [h]
      _ ≤ |y ^ 3 - x ^ 3| := le_abs_self _
  rcases le_total a b with h | h
  · exact hOrdered a b ha h
  · simpa only [abs_sub_comm] using hOrdered b a hb h

/-- A small shift in both coordinates forces a small defect, even if its
anchor lies on the larger scale. -/
theorem cube_defect_abs_le_of_small_shift {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) {d : ℤ} {s : ℤ × ℤ} {N : ℕ}
    (hs : s ∈ defectShifts (Polynomial.X ^ 3) S d)
    (hlin : |s.1| ≤ 3 * (N : ℤ)) (hcub : |s.2| ≤ 3 * (N : ℤ) ^ 3) :
    |d| ≤ 5 * (N : ℤ) := by
  obtain ⟨⟨a, b⟩, hab⟩ := defectShift_anchor (Polynomial.X ^ 3) hs
  have ht : d + ((b : ℕ) : ℤ) - (a : ℕ) = s.1 := by
    have h := congrArg Prod.fst hab
    dsimp [tailShift] at h
    omega
  have hg : ((b : ℕ) : ℤ) ^ 3 - ((a : ℕ) : ℤ) ^ 3 = s.2 := by
    simpa [tailShift, pairWeightDifference] using congrArg Prod.snd hab
  have hpow := abs_sub_pow_three_le_abs_cube_sub ((a : ℕ) : ℤ) ((b : ℕ) : ℤ)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [hg] at hpow
  have hgap : |((b : ℕ) : ℤ) - (a : ℕ)| ≤ 2 * (N : ℤ) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (show 0 ≤ 2 * (N : ℤ) by positivity)
      (by decide : (3 : ℕ) ≠ 0)
    nlinarith only [hlt, hpow, hcub, show 0 ≤ (N : ℤ) ^ 3 by positivity]
  have he : d = s.1 + (((a : ℕ) : ℤ) - (b : ℕ)) := by omega
  calc
    |d| ≤ |s.1| + |((a : ℕ) : ℤ) - (b : ℕ)| := he ▸ abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm ((a : ℕ) : ℤ)]; linarith only [hlin, hgap]

theorem cube_root_sum_le_of_small_shifts {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (N : ℕ) (r : ℤ × ℤ → ℕ)
    (hr : ∀ s, r s ≠ 0 → |s.1| ≤ 3 * (N : ℤ) ∧ |s.2| ≤ 3 * (N : ℤ) ^ 3) :
    nonzeroDefectRootSum (Polynomial.X ^ 3) S r ≤ Real.sqrt
      ((10 * (N : ℝ) + 1) * ∑ d ∈ defects S,
        ∑ s ∈ (defectShifts (Polynomial.X ^ 3) S d).filter (fun s => s.2 ≠ 0),
          (r s : ℝ) ^ 2) := by
  let D := Icc (-5 * (N : ℤ)) (5 * (N : ℤ))
  have hD : D.card = 10 * N + 1 := by
    dsimp only [D]
    rw [Int.card_Icc]
    omega
  have h := nonzeroDefectRootSum_le_sqrt_card_mul_energy (Polynomial.X ^ 3) S r D
    (fun d _ s hs hw => mem_Icc.mpr (by
      have hd := abs_le.mp (cube_defect_abs_le_of_small_shift S (mem_filter.mp hs).1
        (hr s hw).1 (hr s hw).2)
      simpa only [neg_mul] using hd))
  simpa only [hD, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h

private theorem two_pow_dvd_sub_of_cube_sub (k : ℕ) (a b : ℤ)
    (h : (2 : ℤ) ^ (3 * k) ∣ b ^ 3 - a ^ 3) : (2 : ℤ) ^ k ∣ b - a := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have hOriginal := h
    obtain ⟨c, hc⟩ := h
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add] at hc
    let u := a / 2
    let v := b / 2
    let r := Int.emod a 2
    let t := Int.emod b 2
    have ha : a = 2 * u + r := (Int.mul_ediv_add_emod a 2).symm
    have hb : b = 2 * v + t := (Int.mul_ediv_add_emod b 2).symm
    have hr : r = 0 ∨ r = 1 := Int.emod_two_eq_zero_or_one _
    have ht : t = 0 ∨ t = 1 := Int.emod_two_eq_zero_or_one _
    have hParity : r = t := by
      have hEven : (2 : ℤ) ∣ b ^ 3 - a ^ 3 := ⟨4 * ((2 : ℤ) ^ (3 * k) * c), by
        rw [hc]
        ring⟩
      obtain ⟨w, hw⟩ := hEven
      rw [ha, hb] at hw
      rcases hr with hr | hr <;> rcases ht with ht | ht
      · omega
      · rw [hr, ht] at hw
        have he : 2 * (4 * v ^ 3 + 6 * v ^ 2 + 3 * v - 4 * u ^ 3 - w) = -1 := by
          nlinarith only [hw]
        omega
      · rw [hr, ht] at hw
        have he : 2 * (4 * v ^ 3 - 4 * u ^ 3 - 6 * u ^ 2 - 3 * u - w) = 1 := by
          nlinarith only [hw]
        omega
      · omega
    rcases hr with hr | hr
    · have ht : t = 0 := hParity.symm.trans hr
      rw [ha, hb, hr, ht] at hc
      have hSmall : (2 : ℤ) ^ (3 * k) ∣ v ^ 3 - u ^ 3 := ⟨c, by nlinarith only [hc]⟩
      obtain ⟨w, hw⟩ := ih u v hSmall
      refine ⟨w, ?_⟩
      rw [ha, hb, hr, ht, pow_succ]
      nlinarith only [hw]
    · have ht : t = 1 := hParity.symm.trans hr
      let q := b ^ 2 + b * a + a ^ 2
      have hCoprime : IsCoprime (2 : ℤ) q := by
        refine ⟨-(2 * (u ^ 2 + u * v + v ^ 2) + 3 * (u + v) + 1), 1, ?_⟩
        dsimp only [q]
        rw [ha, hb, hr, ht]
        ring
      have hProduct : (2 : ℤ) ^ (3 * (k + 1)) ∣ (b - a) * q := by
        rw [show (b - a) * q = b ^ 3 - a ^ 3 by dsimp [q]; ring]
        exact hOriginal
      have hLarge := (hCoprime.pow_left (m := 3 * (k + 1))).dvd_of_dvd_mul_right hProduct
      exact (pow_dvd_pow _ (show k + 1 ≤ 3 * (k + 1) by omega)).trans hLarge

/-- For a power-of-two dilation, a shift from tails on the dilated
support forces the defect onto the same lattice. -/
theorem cube_defect_dvd_of_dilated_shift {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) {d : ℤ} {s : ℤ × ℤ} (k : ℕ)
    (hs : s ∈ defectShifts (Polynomial.X ^ 3) S d)
    (hlin : (2 : ℤ) ^ k ∣ s.1) (hcub : (2 : ℤ) ^ (3 * k) ∣ s.2) :
    (2 : ℤ) ^ k ∣ d := by
  obtain ⟨⟨a, b⟩, hab⟩ := defectShift_anchor (Polynomial.X ^ 3) hs
  have hg : ((b : ℕ) : ℤ) ^ 3 - ((a : ℕ) : ℤ) ^ 3 = s.2 := by
    simpa [tailShift, pairWeightDifference] using congrArg Prod.snd hab
  have hgap := two_pow_dvd_sub_of_cube_sub k ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) (hg ▸ hcub)
  have ht := congrArg Prod.fst hab
  dsimp [tailShift] at ht
  have he : d = s.1 - (((b : ℕ) : ℤ) - (a : ℕ)) := by omega
  rw [he]
  exact dvd_sub hlin hgap

/-- The small and dilated shifts together cost only a square-root factor
of the undilated support length. -/
theorem cube_root_sum_le_of_small_or_dilated_shifts {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (N k : ℕ)
    (hA : A ⊆ Icc 1 (2 ^ k * N)) (r : ℤ × ℤ → ℕ)
    (hr : ∀ s, r s ≠ 0 →
      (|s.1| ≤ 3 * (N : ℤ) ∧ |s.2| ≤ 3 * (N : ℤ) ^ 3) ∨
      ((2 : ℤ) ^ k ∣ s.1) ∧ ((2 : ℤ) ^ (3 * k) ∣ s.2)) :
    nonzeroDefectRootSum (Polynomial.X ^ 3) S r ≤ Real.sqrt
      ((18 * (N : ℝ) + 2) * ∑ d ∈ defects S,
        ∑ s ∈ (defectShifts (Polynomial.X ^ 3) S d).filter (fun s => s.2 ≠ 0),
          (r s : ℝ) ^ 2) := by
  classical
  let H : ℤ := 2 ^ k
  have hH : 0 < H := by dsimp [H]; positivity
  let B := Icc (-5 * (N : ℤ)) (5 * (N : ℤ))
  let C := (Icc (-4 * (N : ℤ)) (4 * (N : ℤ))).image (fun j => H * j)
  let T d := (defectShifts (Polynomial.X ^ 3) S d).filter (fun s => s.2 ≠ 0)
  have hRow (v : Fin 4 → ↥A) : 0 ≤ linearSum v ∧ linearSum v ≤ 4 * H * (N : ℤ) := by
    have hEntry (i : Fin 4) : ((v i : ℕ) : ℤ) ≤ H * (N : ℤ) := by
      dsimp only [H]
      exact_mod_cast (mem_Icc.mp (hA (v i).property)).2
    refine ⟨sum_nonneg (fun _ _ => Int.natCast_nonneg _), ?_⟩
    calc
      linearSum v ≤ ∑ _ : Fin 4, H * (N : ℤ) := sum_le_sum fun i _ => hEntry i
      _ = _ := by simp [mul_assoc]
  have hSupport (d : ℤ) (hd : d ∈ defects S) (s : ℤ × ℤ) (hs : s ∈ T d)
      (hw : r s ≠ 0) : d ∈ B ∪ C := by
    have hs' := (mem_filter.mp hs).1
    rcases hr s hw with hSmall | hDilated
    · exact mem_union_left _ (mem_Icc.mpr (by
        have h := abs_le.mp (cube_defect_abs_le_of_small_shift S hs' hSmall.1 hSmall.2)
        simpa only [neg_mul] using h))
    · obtain ⟨j, hj⟩ := cube_defect_dvd_of_dilated_shift S k hs' hDilated.1 hDilated.2
      obtain ⟨z, _, hz⟩ := mem_image.mp hd
      change linearSum z.1 - linearSum z.2 = d at hz
      have hUpper : H * j ≤ H * (4 * (N : ℤ)) := by
        change d = H * j at hj
        rw [← hj, ← hz]
        linarith only [(hRow z.1).2, (hRow z.2).1]
      have hLower : H * (-4 * (N : ℤ)) ≤ H * j := by
        change d = H * j at hj
        rw [← hj, ← hz]
        linarith only [(hRow z.2).2, (hRow z.1).1]
      exact mem_union_right _ (mem_image.mpr ⟨j, mem_Icc.mpr
        ⟨(mul_le_mul_iff_right₀ hH).mp hLower, (mul_le_mul_iff_right₀ hH).mp hUpper⟩, hj.symm⟩)
  have hCardB : B.card = 10 * N + 1 := by
    dsimp only [B]
    rw [Int.card_Icc]
    omega
  have hCardC : C.card ≤ 8 * N + 1 := by
    refine card_image_le.trans_eq ?_
    rw [Int.card_Icc]
    omega
  have hCard : (B ∪ C).card ≤ 18 * N + 2 := (card_union_le B C).trans (by omega)
  refine (nonzeroDefectRootSum_le_sqrt_card_mul_energy (Polynomial.X ^ 3) S r (B ∪ C)
    hSupport).trans ?_
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hCard

theorem cube_disjoint_root_sum_small_or_dilated {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (N k : ℕ)
    (hA : A ⊆ Icc 1 (2 ^ k * N)) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let r (s : ℤ × ℤ) := if
      (|s.1| ≤ 3 * (N : ℤ) ∧ |s.2| ≤ 3 * (N : ℤ) ^ 3) ∨
        ((2 : ℤ) ^ k ∣ s.1) ∧ ((2 : ℤ) ^ (3 * k) ∣ s.2)
      then disjointTailCorrelation P A s else 0
    nonzeroDefectRootSum P S r ≤ Real.sqrt
      ((18 * (N : ℝ) + 2) * ∑ d ∈ defects S,
        ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
          (disjointTailCorrelation P A s : ℝ) ^ 2) := by
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let eligible (s : ℤ × ℤ) :=
    (|s.1| ≤ 3 * (N : ℤ) ∧ |s.2| ≤ 3 * (N : ℤ) ^ 3) ∨
      ((2 : ℤ) ^ k ∣ s.1) ∧ ((2 : ℤ) ^ (3 * k) ∣ s.2)
  let r (s : ℤ × ℤ) := if eligible s then disjointTailCorrelation P A s else 0
  change nonzeroDefectRootSum P S r ≤ _
  have hSupport (s) (hs : r s ≠ 0) : eligible s := by
    by_contra h
    exact hs (by simp [r, h])
  refine (cube_root_sum_le_of_small_or_dilated_shifts S N k hA r hSupport).trans ?_
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => sum_le_sum fun s _ => ?_) (by positivity)
  have hr : r s ≤ disjointTailCorrelation P A s := by
    dsimp only [r]
    split_ifs <;> simp
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) 2

/-- For the pure cube, each frozen collision contributes to the disjoint
nonzero weights at its own defect and shift. -/
theorem frozenCollisions_card_le_disjoint_nonzero_sum (A : Finset ℕ) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let S := frozenCollisions P A
    S.card ≤ ∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
      disjointTailCorrelation P A s := by
  classical
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let S := frozenCollisions P A
  let U := (defects S).sigma fun d =>
    ((defectShifts P S d).filter (fun s => s.2 ≠ 0)).sigma (disjointTailFiber P A 3)
  let f (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
      Σ _ : ℤ, Σ _ : ℤ × ℤ, (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    ⟨(firstPairAndDefect z).2, tailShift P (firstPairAndDefect z), tailPair z⟩
  have hData (z) (hz : z ∈ S) : polynomialSum P z.1 = polynomialSum P z.2 ∧
      ∀ i j, z.1 i ≠ z.2 j := by
    have hz' := (mem_filter.mp hz).2
    refine ⟨hz'.1, fun i j h => hz'.2.1 (i, j) ?_⟩
    exact congrArg Subtype.val h
  have hCube (x : ℤ) : P.eval x = x ^ 3 := by simp [P]
  have hCount : S.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have hz' := mem_coe.mp hz
      obtain ⟨hWeight, hCross⟩ := hData z hz'
      have hd : (f z).1 ∈ defects S := mem_image_of_mem _ hz'
      have hs : (f z).2.1 ∈ defectShifts P S (f z).1 := mem_image_of_mem _ (mem_image_of_mem _
        (mem_filter.mpr ⟨hz', mem_singleton_self _⟩))
      have hg : (f z).2.1.2 ≠ 0 := by
        simp only [f, tailShift, pairWeightDifference, firstPairAndDefect, hCube]
        have ha : (0 : ℤ) ≤ (z.1 0 : ℕ) := Int.natCast_nonneg _
        have hb : (0 : ℤ) ≤ (z.2 0 : ℕ) := Int.natCast_nonneg _
        intro h
        have he : ((z.2 0 : ℕ) : ℤ) = (z.1 0 : ℕ) :=
          (pow_left_inj₀ hb ha (by decide : (3 : ℕ) ≠ 0)).mp (sub_eq_zero.mp h)
        exact hCross 0 0 (Subtype.ext (Int.ofNat_inj.mp he.symm))
      refine mem_coe.mpr (mem_sigma.mpr ⟨hd, mem_sigma.mpr ⟨mem_filter.mpr ⟨hs, hg⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ ?_⟩,
          fun i j => hCross i.succ j.succ⟩⟩⟩)
      · simp only [f, tailPair, tailShift, firstPairAndDefect, linearSum, Prod.fst_add]
        rw [Fin.sum_univ_succ (fun i : Fin 4 => ((z.1 i : ℕ) : ℤ)),
          Fin.sum_univ_succ (fun i : Fin 4 => ((z.2 i : ℕ) : ℤ))]
        ring
      · simp only [f, tailPair, tailShift, firstPairAndDefect, pairWeightDifference, polynomialSum,
          Prod.snd_add]
        simp only [polynomialSum] at hWeight
        rw [Fin.sum_univ_succ (fun i : Fin 4 => P.eval ((z.1 i : ℕ) : ℤ)),
          Fin.sum_univ_succ (fun i : Fin 4 => P.eval ((z.2 i : ℕ) : ℤ))] at hWeight
        linarith only [hWeight]
    · intro z hz w _ he
      have hd := congrArg Sigma.fst he
      have hs := congrArg (fun x => x.2.1) he
      have hTail := congrArg (fun x => x.2.2) he
      have ht := congrArg Prod.fst hs
      have hg := congrArg Prod.snd hs
      simp only [f, tailShift, firstPairAndDefect] at hd ht
      simp only [f, tailShift, firstPairAndDefect, pairWeightDifference, hCube] at hg
      have ht' : ((z.2 0 : ℕ) : ℤ) - (z.1 0 : ℕ) = (w.2 0 : ℕ) - (w.1 0 : ℕ) := by omega
      have ht0 : ((z.2 0 : ℕ) : ℤ) - (z.1 0 : ℕ) ≠ 0 := by
        intro h
        exact (hData z (mem_coe.mp hz)).2 0 0
          (Subtype.ext (Int.ofNat_inj.mp (sub_eq_zero.mp h).symm))
      obtain ⟨h1, h2⟩ := cubeGap_pair_eq _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) ht' ht0 hg
      apply Prod.ext <;> funext i
      · refine Fin.cases (Subtype.ext (Int.ofNat_inj.mp h1)) (fun j => ?_) i
        exact congrArg (fun v => v.1 j) hTail
      · refine Fin.cases (Subtype.ext (Int.ofNat_inj.mp h2)) (fun j => ?_) i
        exact congrArg (fun v => v.2 j) hTail
  simpa only [U, card_sigma, disjointTailCorrelation] using hCount

private theorem cube_add_cube_eq_zero {a b : ℤ} (h : a ^ 3 + b ^ 3 = 0) :
    a + b = 0 := by
  have he : a ^ 3 = (-b) ^ 3 := by nlinarith only [h]
  have hpow : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hab : a = -b := hpow.pow_injective he
  omega

private theorem no_three_nonzero_cubes {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) : False := by
  have hFLT := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
  exact hFLT a b (-c) ha hb (neg_ne_zero.mpr hc) (by nlinarith only [h])

private theorem signed_cube_block_size {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (x : ι → ℤ) (hx : ∀ i ∈ T, x i ≠ 0) (hc : ∑ i ∈ T, x i ^ 3 = 0) :
    T.card = 0 ∨ T.card = 2 ∨ 4 ≤ T.card := by
  by_contra! h
  have hs : T.card = 1 ∨ T.card = 3 := by omega
  rcases hs with h1 | h3
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    apply pow_ne_zero 3 (hx a (mem_singleton_self a))
    rwa [sum_singleton] at hc
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
    simp only [sum_insert, mem_insert, mem_singleton, hab, hac, hbc, or_self,
      not_false_eq_true, sum_singleton] at hc
    exact no_three_nonzero_cubes (hx a (by simp)) (hx b (by simp)) (hx c (by simp))
      (by linarith only [hc])

private theorem signed_cube_block_two {ι : Type*} [DecidableEq ι] {T : Finset ι}
    (x : ι → ℤ) (hT : T.card = 2) (hc : ∑ i ∈ T, x i ^ 3 = 0) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ x i + x j = 0 ∧ ∑ i ∈ T, x i = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
  have h := cube_add_cube_eq_zero (by simpa [hab] using hc)
  exact ⟨a, by simp, b, by simp, hab, h, by simpa [hab] using h⟩

private theorem signed_cube_block_four {ι : Type*} [DecidableEq ι] {T : Finset ι}
    (x : ι → ℤ) (hT : T.card = 4) (hc : ∑ i ∈ T, x i ^ 3 = 0)
    (hl : ∑ i ∈ T, x i = 0) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ x i + x j = 0 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp hT
  simp [sum_insert, hab, hac, had, hbc, hbd, hcd] at hc hl
  have hd : x d = -(x a + x b + x c) := by omega
  rw [hd] at hc
  have hp : 3 * ((x a + x b) * (x a + x c) * (x b + x c)) = 0 := by
    nlinarith only [hc]
  rcases (mul_eq_zero.mp hp).resolve_left (by decide) |> mul_eq_zero.mp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨a, by simp, b, by simp, hab, h⟩
    · exact ⟨a, by simp, c, by simp, hac, h⟩
  · exact ⟨b, by simp, c, by simp, hbc, h⟩

private theorem abs_sum_pow_le_card_mul {ι : Type*} (T : Finset ι)
    (x : ι → ℤ) {N : ℤ} (hx : ∀ i ∈ T, |x i| ≤ N) (k : ℕ) :
    |∑ i ∈ T, x i ^ k| ≤ T.card * N ^ k := by
  calc
    _ ≤ ∑ i ∈ T, |x i ^ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T, N ^ k := sum_le_sum fun i hi => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i hi) _
    _ = _ := by simp

private theorem split_cube_balance {L U H : ℤ} (hH : 0 < H)
    (hL : |L| < H ^ 3) (h : L + H ^ 3 * U = 0) : L = 0 ∧ U = 0 := by
  have hPow : 0 < H ^ 3 := by positivity
  have ha : |L| = H ^ 3 * |U| := by
    rw [show L = -(H ^ 3 * U) by linarith only [h], abs_neg, abs_mul,
      abs_of_pos hPow]
  have hU : |U| < 1 := by
    rw [← mul_lt_mul_iff_right₀ hPow, ← ha, mul_one]
    exact hL
  have hU0 : U = 0 := by have := abs_lt.mp hU; omega
  exact ⟨by simp [hU0] at h; exact h, hU0⟩

private theorem split_linear_digits {L U L' U' H : ℤ}
    (hH : 0 < H) (hL : |L - L'| < H) (he : L + H * U = L' + H * U') :
    L = L' ∧ U = U' := by
  have ha : |L - L'| = H * |U - U'| := by
    rw [show L - L' = -(H * (U - U')) by linarith only [he], abs_neg, abs_mul,
      abs_of_pos hH]
  have hU : |U - U'| < 1 := by
    rw [← mul_lt_mul_iff_right₀ hH, ← ha, mul_one]
    exact hL
  have hE := abs_lt.mp hU
  have hUU : U = U' := by omega
  exact ⟨by simpa [hUU] using he, hUU⟩

/-- A collision on two separated scales has four coordinates on each scale
whenever both scales occur. The linear balance of each block is nonzero. -/
theorem cube_two_scale_mixed_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 8) (T : Finset ι) (x : ι → ℤ) {N H : ℤ}
    (hN : 0 ≤ N) (hH : 0 < H) (hSep : 8 * N ^ 3 < H ^ 3)
    (hx : ∀ i, x i ≠ 0 ∧ |x i| ≤ N)
    (hNoOpp : ∀ i j, i ≠ j → (i ∈ T ↔ j ∈ T) → x i + x j ≠ 0)
    (hCube : (∑ i ∈ Tᶜ, x i ^ 3) + H ^ 3 * (∑ i ∈ T, x i ^ 3) = 0)
    (hLo : Tᶜ.Nonempty) (hHi : T.Nonempty) :
    Tᶜ.card = 4 ∧ T.card = 4 ∧
      (∑ i ∈ Tᶜ, x i) ≠ 0 ∧ (∑ i ∈ T, x i) ≠ 0 := by
  have hCard : Tᶜ.card + T.card = 8 := by rw [card_compl_add_card, hι]
  have hLowBound := abs_sum_pow_le_card_mul Tᶜ x (fun i _ => (hx i).2) 3
  have hLowCube : |∑ i ∈ Tᶜ, x i ^ 3| < H ^ 3 := by
    refine (hLowBound.trans ?_).trans_lt hSep
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show Tᶜ.card ≤ 8 by omega))
      (by positivity)
  obtain ⟨hCL, hCH⟩ := split_cube_balance hH hLowCube hCube
  have hBlock (U : Finset ι) (hU : U.Nonempty) (hC : ∑ i ∈ U, x i ^ 3 = 0)
      (hOpp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i + x j ≠ 0) :
      4 ≤ U.card := by
    rcases signed_cube_block_size U x (fun i _ => (hx i).1) hC with h | h | h
    · exact ((card_pos.mpr hU).ne' h).elim
    · obtain ⟨i, hi, j, hj, hij, he, _⟩ := signed_cube_block_two x h hC
      exact (hOpp i hi j hj hij he).elim
    · exact h
  have hLowOpp (i) (hi : i ∈ Tᶜ) (j) (hj : j ∈ Tᶜ) (hij : i ≠ j) :
      x i + x j ≠ 0 :=
    hNoOpp i j hij ⟨fun h => (mem_compl.mp hi h).elim, fun h => (mem_compl.mp hj h).elim⟩
  have hHighOpp (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hij : i ≠ j) :
      x i + x j ≠ 0 := hNoOpp i j hij ⟨fun _ => hj, fun _ => hi⟩
  have hL := hBlock Tᶜ hLo hCL hLowOpp
  have hU := hBlock T hHi hCH hHighOpp
  have hL4 : Tᶜ.card = 4 := by omega
  have hU4 : T.card = 4 := by omega
  refine ⟨hL4, hU4, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi, j, hj, hij, he⟩ := signed_cube_block_four x hL4 hCL h
    exact hLowOpp i hi j hj hij he
  · intro h
    obtain ⟨i, hi, j, hj, hij, he⟩ := signed_cube_block_four x hU4 hCH h
    exact hHighOpp i hi j hj hij he

private theorem cube_two_scale_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 8) (T : Finset ι) (x : ι → ℤ) {N H : ℤ}
    (hN : 0 ≤ N) (hH : 0 < H) (hSep : 8 * N ^ 3 < H ^ 3)
    (hx : ∀ i, |x i| ≤ N)
    (hCube : (∑ i ∈ Tᶜ, x i ^ 3) + H ^ 3 * (∑ i ∈ T, x i ^ 3) = 0) :
    (∑ i ∈ Tᶜ, x i ^ 3) = 0 ∧ (∑ i ∈ T, x i ^ 3) = 0 := by
  apply split_cube_balance hH _ hCube
  have hCard : Tᶜ.card + T.card = 8 := by rw [card_compl_add_card, hι]
  refine ((abs_sum_pow_le_card_mul Tᶜ x (fun i _ => hx i) 3).trans ?_).trans_lt hSep
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show Tᶜ.card ≤ 8 by omega))
    (by positivity)

/-- Any completion of the same defect as a mixed disjoint witness has
four entries per scale, even when disjointness is known only for the witness. -/
theorem cube_two_scale_mixed_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 8) (T U : Finset ι) (x y : ι → ℤ) {N H : ℤ}
    (hN : 0 ≤ N) (hSep : 16 * N < H)
    (hx : ∀ i, x i ≠ 0 ∧ |x i| ≤ N) (hy : ∀ i, y i ≠ 0 ∧ |y i| ≤ N)
    (hNoOpp : ∀ i j, i ≠ j → (i ∈ T ↔ j ∈ T) → x i + x j ≠ 0)
    (hxCube : (∑ i ∈ Tᶜ, x i ^ 3) + H ^ 3 * (∑ i ∈ T, x i ^ 3) = 0)
    (hyCube : (∑ i ∈ Uᶜ, y i ^ 3) + H ^ 3 * (∑ i ∈ U, y i ^ 3) = 0)
    (hDefect : (∑ i ∈ Tᶜ, x i) + H * (∑ i ∈ T, x i) =
      (∑ i ∈ Uᶜ, y i) + H * (∑ i ∈ U, y i))
    (hLo : Tᶜ.Nonempty) (hHi : T.Nonempty) :
    Uᶜ.card = 4 ∧ U.card = 4 ∧
      (∑ i ∈ Uᶜ, y i ^ 3) = 0 ∧ (∑ i ∈ U, y i ^ 3) = 0 ∧
      (∑ i ∈ Uᶜ, y i) ≠ 0 ∧ (∑ i ∈ U, y i) ≠ 0 := by
  have hH : 0 < H := (by positivity : 0 ≤ 16 * N).trans_lt hSep
  have hSepCube : 8 * N ^ 3 < H ^ 3 := by
    have h := pow_lt_pow_left₀ hSep (by positivity : 0 ≤ 16 * N) (by decide : (3 : ℕ) ≠ 0)
    nlinarith only [h, show 0 ≤ N ^ 3 by positivity]
  obtain ⟨_, _, hxLo, hxHi⟩ :=
    cube_two_scale_mixed_blocks hι T x hN hH hSepCube hx hNoOpp hxCube hLo hHi
  obtain ⟨hyCL, hyCH⟩ := cube_two_scale_components hι U y hN hH hSepCube
    (fun i => (hy i).2) hyCube
  have hSumBound (V : Finset ι) (z : ι → ℤ) (hz : ∀ i, |z i| ≤ N) :
      |∑ i ∈ V, z i| ≤ 8 * N := by
    have hv : V.card ≤ 8 := by simpa [hι] using (card_le_univ V)
    simpa only [pow_one] using (abs_sum_pow_le_card_mul V z (fun i _ => hz i) 1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (pow_nonneg hN 1))
  have hDiff : |(∑ i ∈ Tᶜ, x i) - (∑ i ∈ Uᶜ, y i)| < H := by
    refine (abs_sub _ _).trans_lt ?_
    linarith only [hSumBound Tᶜ x (fun i => (hx i).2),
      hSumBound Uᶜ y (fun i => (hy i).2), hSep]
  obtain ⟨hLL, hHH⟩ := split_linear_digits hH hDiff hDefect
  have hyLo : (∑ i ∈ Uᶜ, y i) ≠ 0 := hLL ▸ hxLo
  have hyHi : (∑ i ∈ U, y i) ≠ 0 := hHH ▸ hxHi
  have hSize (V : Finset ι) (hc : ∑ i ∈ V, y i ^ 3 = 0)
      (hl : (∑ i ∈ V, y i) ≠ 0) : 4 ≤ V.card := by
    rcases signed_cube_block_size V y (fun i _ => (hy i).1) hc with h | h | h
    · exact (hl (by simp [card_eq_zero.mp h])).elim
    · obtain ⟨_, _, _, _, _, _, hzero⟩ := signed_cube_block_two y h hc
      exact (hl hzero).elim
    · exact h
  have hL := hSize Uᶜ hyCL hyLo
  have hU := hSize U hyCH hyHi
  have hCard : Uᶜ.card + U.card = 8 := by rw [card_compl_add_card, hι]
  exact ⟨by omega, by omega, hyCL, hyCH, hyLo, hyHi⟩

private def signedCubePairs (N V : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-N) N) ×ˢ (Icc (-N) N)).filter (fun z => z.1 ^ 3 + z.2 ^ 3 = V)

private theorem signedCubePairs_card_le (N V : ℤ) (hV : V ≠ 0) :
    (signedCubePairs N V).card ≤ 2 * (Taskdda5bdAux.sdiv V).card := by
  classical
  let f (z : ℤ × ℤ) : ℤ × Bool := (z.1 + z.2, decide (z.1 ≤ z.2))
  have hCube (z) (hz : z ∈ signedCubePairs N V) : z.1 ^ 3 + z.2 ^ 3 = V :=
    (mem_filter.mp hz).2
  have hFactor (z) (hz : z ∈ signedCubePairs N V) :
      (z.1 + z.2) * ((z.1 + z.2) ^ 2 - 3 * (z.1 * z.2)) = V := by
    nlinarith only [hCube z hz]
  have hCount : (signedCubePairs N V).card ≤
      ((Taskdda5bdAux.sdiv V) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_coe.mpr (mem_product.mpr
        ⟨Taskdda5bdAux.mem_sdiv hV ⟨_, (hFactor z (mem_coe.mp hz)).symm⟩, mem_univ _⟩)
    · intro z hz w hw he
      have hs : z.1 + z.2 = w.1 + w.2 := congrArg Prod.fst he
      have hd : z.1 + z.2 ≠ 0 := by
        intro h
        exact hV (by simpa [h] using (hFactor z (mem_coe.mp hz)).symm)
      have hf := (hFactor z (mem_coe.mp hz)).trans (hFactor w (mem_coe.mp hw)).symm
      rw [← hs] at hf
      have hp : z.1 * z.2 = w.1 * w.2 :=
        by linarith only [mul_left_cancel₀ hd hf]
      have hz' : (z.1 - w.1) * (z.1 - w.2) = 0 := by
        have hMul := congrArg (fun t : ℤ => z.1 * t) hs
        nlinarith only [hMul, hp]
      rcases mul_eq_zero.mp hz' with hz' | hz'
      · have hz1 : z.1 = w.1 := by omega
        exact Prod.ext hz1 (by omega)
      · have hz1 : z.1 = w.2 := by omega
        have hz2 : z.2 = w.1 := by omega
        have hOrder : (z.1 ≤ z.2) ↔ (w.1 ≤ w.2) := by
          have hBool : decide (z.1 ≤ z.2) = decide (w.1 ≤ w.2) := congrArg Prod.snd he
          exact decide_eq_decide.mp hBool
        exact Prod.ext (by omega) (by omega)
  simpa [card_product, mul_comm] using hCount

private def signedCubeQuadruples (N : ℤ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-N) N).filter
    (fun x => (∑ i, x i ^ 3) = 0 ∧ (∑ i, x i) ≠ 0)

private theorem signedCubeQuadruples_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ((signedCubeQuadruples N).card : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hd⟩ := CubicDivisor.uniform 2 ε hε
  refine ⟨18 * C, by positivity, ?_⟩
  intro N hN
  let D := Icc (-(N : ℤ)) (N : ℤ)
  let Q := signedCubeQuadruples N
  let f (x : Fin 4 → ℤ) := (x 0, x 1)
  have hMaps : ∀ x ∈ Q, f x ∈ D ×ˢ D := by
    intro x hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp (mem_filter.mp hx).1 0,
      Fintype.mem_piFinset.mp (mem_filter.mp hx).1 1⟩
  have hFiber (p : ℤ × ℤ) (hp : p ∈ D ×ˢ D) :
      (((Q.filter fun x => f x = p).card : ℕ) : ℝ) ≤ 2 * C * (N : ℝ) ^ ε := by
    let V := -(p.1 ^ 3 + p.2 ^ 3)
    let Z := Q.filter fun x => f x = p
    have hData (x) (hx : x ∈ Z) : x 0 = p.1 ∧ x 1 = p.2 ∧
        x 2 ^ 3 + x 3 ^ 3 = V ∧ x 0 + x 1 + x 2 + x 3 ≠ 0 := by
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      obtain ⟨_, hCube, hLin⟩ := mem_filter.mp hx
      have h0 : x 0 = p.1 := congrArg Prod.fst he
      have h1 : x 1 = p.2 := congrArg Prod.snd he
      simp only [Fin.sum_univ_four, h0, h1] at hCube hLin
      exact ⟨h0, h1, by dsimp [V]; linarith only [hCube],
        by rw [h0, h1]; exact fun h => hLin (by linarith only [h])⟩
    by_cases hV : V = 0
    · have hEmpty : Z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨h0, h1, h23, hAll⟩ := hData x hx
        have h01 : x 0 ^ 3 + x 1 ^ 3 = 0 := by
          rw [h0, h1]
          dsimp [V] at hV
          omega
        exact hAll (by linarith only [cube_add_cube_eq_zero h01,
          cube_add_cube_eq_zero (h23.trans hV)])
      change (Z.card : ℝ) ≤ _
      rw [hEmpty, card_empty, Nat.cast_zero]
      positivity
    have hCount : Z.card ≤ (signedCubePairs N V).card := by
      apply card_le_card_of_injOn (fun x => (x 2, x 3))
      · intro x hx
        have hx' := mem_coe.mp hx
        have hxD := Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hx').1).1
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hxD 2, hxD 3⟩, (hData x hx').2.2.1⟩)
      · intro x hx y hy he
        obtain ⟨h0, h1, _, _⟩ := hData x (mem_coe.mp hx)
        obtain ⟨h0', h1', _, _⟩ := hData y (mem_coe.mp hy)
        funext i
        fin_cases i
        exacts [h0.trans h0'.symm, h1.trans h1'.symm, congrArg Prod.fst he, congrArg Prod.snd he]
    obtain ⟨hp0, hp1⟩ := mem_product.mp hp
    have hBound (a : ℤ) (ha : a ∈ D) : |a ^ 3| ≤ (N : ℤ) ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (mem_Icc.mp ha)) _
    have hVsize : V.natAbs ≤ 2 * N ^ 3 := by
      have hAbs : |V| ≤ 2 * (N : ℤ) ^ 3 := by
        dsimp [V]
        rw [abs_neg]
        exact (abs_add_le _ _).trans (by linarith only [hBound p.1 hp0, hBound p.2 hp1])
      exact_mod_cast (show (V.natAbs : ℤ) ≤ 2 * (N : ℤ) ^ 3 by simpa using hAbs)
    have hDiv : ((Taskdda5bdAux.sdiv V).card : ℝ) ≤ C * (N : ℝ) ^ ε := by
      have h := hd N hN V hVsize
      have h1 : 1 ≤ (V.natAbs.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr
          (show V.natAbs.divisors.Nonempty from ⟨1, Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr hV)⟩)
      refine (Nat.cast_le.mpr (Taskdda5bdAux.card_sdiv_le V)).trans ?_
      push_cast
      nlinarith only [h, h1, sq_nonneg ((V.natAbs.divisors.card : ℝ) - 1)]
    exact (Nat.cast_le.mpr (hCount.trans (signedCubePairs_card_le N V hV))).trans (by
      push_cast
      nlinarith only [hDiv])
  have hD : (D.card : ℝ) ≤ 3 * (N : ℝ) := by
    have hCard : D.card ≤ 3 * N := by
      dsimp [D]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hCard
  change (Q.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hMaps, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ D ×ˢ D, 2 * C * (N : ℝ) ^ ε := sum_le_sum hFiber
    _ = (D.card : ℝ) ^ 2 * (2 * C * (N : ℝ) ^ ε) := by
      simp [sum_const, nsmul_eq_mul, card_product, pow_two]
    _ ≤ (3 * (N : ℝ)) ^ 2 * (2 * C * (N : ℝ) ^ ε) := by gcongr
    _ = _ := by ring

private def signedMixedCubeVectors {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℤ) :
    Finset (Finset ι × (ι → ℤ)) :=
  ((univ : Finset (Finset ι)) ×ˢ (Fintype.piFinset fun _ : ι => Icc (-N) N)).filter
    (fun z => z.1ᶜ.card = 4 ∧ z.1.card = 4 ∧
      (∑ i ∈ z.1ᶜ, z.2 i ^ 3) = 0 ∧ (∑ i ∈ z.1, z.2 i ^ 3) = 0 ∧
      (∑ i ∈ z.1ᶜ, z.2 i) ≠ 0 ∧ (∑ i ∈ z.1, z.2 i) ≠ 0)

private theorem signedMixedCubeVectors_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 8) (N : ℤ) :
    (signedMixedCubeVectors (ι := ι) N).card ≤ 256 * (signedCubeQuadruples N).card ^ 2 := by
  classical
  let W := signedMixedCubeVectors (ι := ι) N
  have hMaps : ∀ z ∈ W, z.1 ∈ (univ : Finset (Finset ι)) := fun _ _ => mem_univ _
  change W.card ≤ _
  rw [card_eq_sum_card_fiberwise hMaps]
  have hFiber (T : Finset ι) :
      (W.filter (fun z => z.1 = T)).card ≤ (signedCubeQuadruples N).card ^ 2 := by
    let Z := W.filter (fun z => z.1 = T)
    change Z.card ≤ _
    by_cases hZ : Z.Nonempty
    · obtain ⟨z, hz⟩ := hZ
      have hData (w) (hw : w ∈ Z) :
          w.1 = T ∧ (∀ i, w.2 i ∈ Icc (-N) N) ∧ Tᶜ.card = 4 ∧ T.card = 4 ∧
          (∑ i ∈ Tᶜ, w.2 i ^ 3) = 0 ∧ (∑ i ∈ T, w.2 i ^ 3) = 0 ∧
          (∑ i ∈ Tᶜ, w.2 i) ≠ 0 ∧ (∑ i ∈ T, w.2 i) ≠ 0 := by
        obtain ⟨hw, hMask⟩ := mem_filter.mp hw
        obtain ⟨hMem, hCube⟩ := mem_filter.mp hw
        rw [hMask] at hCube
        exact ⟨hMask, Fintype.mem_piFinset.mp (mem_product.mp hMem).2, hCube⟩
      obtain ⟨_, _, hL, hH, _, _, _, _⟩ := hData z hz
      let e (U : Finset ι) (hU : U.card = 4) : Fin 4 ≃ ↥U :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans hU)).symm
      let f (w : Finset ι × (ι → ℤ)) :=
        (fun i => w.2 (e Tᶜ hL i), fun i => w.2 (e T hH i))
      have hReindex (U : Finset ι) (hU : U.card = 4) (g : ι → ℤ) :
          (∑ i : Fin 4, g (e U hU i)) = ∑ i ∈ U, g i := by
        exact ((e U hU).sum_comp (fun i : ↥U => g i)).trans (sum_attach U g)
      rw [sq, ← card_product]
      apply card_le_card_of_injOn f
      · intro w hw
        obtain ⟨_, hMem, _, _, hCL, hCH, hLL, hLH⟩ := hData w (mem_coe.mp hw)
        have hPacked (U : Finset ι) (hU : U.card = 4)
            (hC : ∑ i ∈ U, w.2 i ^ 3 = 0) (hLin : (∑ i ∈ U, w.2 i) ≠ 0) :
            (fun i => w.2 (e U hU i)) ∈ signedCubeQuadruples N := by
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hMem _), ?_, ?_⟩
          · exact (hReindex U hU (fun i => w.2 i ^ 3)).trans hC
          · exact fun h => hLin ((hReindex U hU w.2).symm.trans h)
        exact mem_coe.mpr (mem_product.mpr ⟨hPacked _ hL hCL hLL, hPacked _ hH hCH hLH⟩)
      · intro u hu v hv he
        apply Prod.ext ((hData u (mem_coe.mp hu)).1.trans (hData v (mem_coe.mp hv)).1.symm)
        funext i
        by_cases hi : i ∈ T
        · obtain ⟨j, hj⟩ := (e T hH).surjective ⟨i, hi⟩
          have h := congrArg (fun w => w.2 j) he
          simpa [f, hj] using h
        · obtain ⟨j, hj⟩ := (e Tᶜ hL).surjective ⟨i, mem_compl.mpr hi⟩
          have h := congrArg (fun w => w.1 j) he
          simpa [f, hj] using h
    · rw [not_nonempty_iff_eq_empty.mp hZ]
      simp
  calc
    _ ≤ ∑ _ : Finset ι, (signedCubeQuadruples N).card ^ 2 := sum_le_sum (fun T _ => hFiber T)
    _ = _ := by simp [Fintype.card_finset, hι]

private def signedRows {A : Finset ℕ} {k : ℕ} (z : (Fin k → ↥A) × (Fin k → ↥A))
    (i : Fin k ⊕ Fin k) : ℤ :=
  i.elim (fun j => (z.1 j : ℕ)) (fun j => -((z.2 j : ℕ) : ℤ))

private def cubeScaleMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℤ) (z : ι → ℤ) : Finset ι :=
  univ.filter (fun i => N < |z i|)

private def cubeScaleBase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N H : ℤ) (z : ι → ℤ) (i : ι) : ℤ :=
  if i ∈ cubeScaleMask N z then z i / H else z i

private theorem cubeScale_decode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ℕ} {N H : ℕ} (hJ : J ⊆ Icc 1 N) (hH : N < H)
    (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ∈ J ∪ J.image (fun j => H * j)) (i : ι) :
    let T := cubeScaleMask N z
    let x := cubeScaleBase N H z
    x i ≠ 0 ∧ |x i| ≤ (N : ℤ) ∧ z i = if i ∈ T then (H : ℤ) * x i else x i := by
  dsimp only
  have hH0 : (H : ℤ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  rcases mem_union.mp (hz i) with h | h
  · have hRange := mem_Icc.mp (hJ h)
    have hBound : |z i| ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using
      (Int.ofNat_le.mpr hRange.2)
    have hNZ : z i ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hLow : i ∉ cubeScaleMask N z := by simp [cubeScaleMask, not_lt.mpr hBound]
    simpa only [cubeScaleBase, ite_eq_right hLow, and_true] using And.intro hNZ hBound
  · obtain ⟨j, hj, he⟩ := mem_image.mp h
    obtain ⟨hj1, hjN⟩ := mem_Icc.mp (hJ hj)
    have hjpos : (0 : ℤ) < j := by exact_mod_cast (show 0 < j by omega)
    have habs : |z i| = (H : ℤ) * (j : ℤ) := by
      have hCast : ((z i).natAbs : ℤ) = ((H * j : ℕ) : ℤ) :=
        congrArg (fun a : ℕ => (a : ℤ)) he.symm
      simpa only [Int.natCast_natAbs, Nat.cast_mul] using hCast
    have hBound : |z i| > (N : ℤ) := by
      rw [habs]
      exact (Int.ofNat_lt.mpr hH).trans_le
        (le_mul_of_one_le_right (by positivity) (Int.ofNat_le.mpr hj1))
    have hHigh : i ∈ cubeScaleMask N z := by simp [cubeScaleMask, hBound]
    obtain ⟨q, hq, hqN, heq⟩ :
        ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (N : ℤ) ∧ z i = H * q := by
      rcases le_total 0 (z i) with hi | hi
      · rw [abs_of_nonneg hi] at habs
        exact ⟨j, hjpos.ne', by simpa using Int.ofNat_le.mpr hjN, habs⟩
      · rw [abs_of_nonpos hi] at habs
        exact ⟨-(j : ℤ), neg_ne_zero.mpr hjpos.ne', by simpa using Int.ofNat_le.mpr hjN,
          by linarith only [habs]⟩
    have hx : cubeScaleBase N H z i = q := by
      simp only [cubeScaleBase, ite_eq_left hHigh]
      rw [heq, Int.mul_ediv_cancel_left _ hH0]
    rw [ite_eq_left hHigh, hx]
    exact ⟨hq, hqN, heq⟩

private theorem cubeScale_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ℕ} {N H : ℕ} (hJ : J ⊆ Icc 1 N) (hH : N < H)
    (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ∈ J ∪ J.image (fun j => H * j)) (k : ℕ) :
    let T := cubeScaleMask N z
    let x := cubeScaleBase N H z
    (∑ i, z i ^ k) = (∑ i ∈ Tᶜ, x i ^ k) + (H : ℤ) ^ k * (∑ i ∈ T, x i ^ k) := by
  dsimp only
  let T := cubeScaleMask N z
  let x := cubeScaleBase N H z
  change _ = (∑ i ∈ Tᶜ, x i ^ k) + (H : ℤ) ^ k * (∑ i ∈ T, x i ^ k)
  rw [← sum_compl_add_sum T (fun i => z i ^ k), mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [(cubeScale_decode hJ hH z hz i).2.2, ite_eq_right (mem_compl.mp hi)]
  · refine sum_congr rfl fun i hi => ?_
    rw [(cubeScale_decode hJ hH z hz i).2.2, ite_eq_left hi, mul_pow]

private theorem signedRows_label {A : Finset ℕ} {k : ℕ}
    (z : (Fin k → ↥A) × (Fin k → ↥A)) :
    (∑ i, signedRows z i) = linearSum z.1 - linearSum z.2 ∧
    (∑ i, signedRows z i ^ 3) =
      polynomialSum (Polynomial.X ^ 3) z.1 - polynomialSum (Polynomial.X ^ 3) z.2 := by
  constructor <;> rw [Fintype.sum_sum_type]
  · simp [signedRows, linearSum, sum_neg_distrib, sub_eq_add_neg]
  · have hNeg (a : ℤ) : (-a) ^ 3 = -(a ^ 3) := by ring
    simp [signedRows, polynomialSum, hNeg, sum_neg_distrib, sub_eq_add_neg]

private theorem signedRows_injective {A : Finset ℕ} {k : ℕ} :
    Function.Injective (signedRows (A := A) (k := k)) := by
  intro u v h
  apply Prod.ext <;> funext i <;> apply Subtype.ext
  · exact Int.ofNat_inj.mp (congrFun h (Sum.inl i))
  · exact Int.ofNat_inj.mp (neg_inj.mp (congrFun h (Sum.inr i)))

private theorem signedRows_noOpp {A : Finset ℕ} {k : ℕ}
    (z : (Fin k → ↥A) × (Fin k → ↥A)) (hA : ∀ a ∈ A, 0 < a)
    (hCross : ∀ i j, z.1 i ≠ z.2 j) (i j : Fin k ⊕ Fin k) :
    signedRows z i + signedRows z j ≠ 0 := by
  have hL (i : Fin k) : (0 : ℤ) < (z.1 i : ℕ) := by exact_mod_cast hA _ (z.1 i).property
  have hR (i : Fin k) : (0 : ℤ) < (z.2 i : ℕ) := by exact_mod_cast hA _ (z.2 i).property
  rcases i with i | i <;> rcases j with j | j <;> simp only [signedRows, Sum.elim_inl, Sum.elim_inr]
  · linarith only [hL i, hL j]
  · intro h
    exact hCross i j (Subtype.ext (Int.ofNat_inj.mp (by omega)))
  · intro h
    exact hCross j i (Subtype.ext (Int.ofNat_inj.mp (by omega)))
  · linarith only [hR i, hR j]

private theorem signedRows_mem_scales {A J : Finset ℕ} {H k : ℕ}
    (hA : A ⊆ J ∪ J.image (fun j => H * j))
    (z : (Fin k → ↥A) × (Fin k → ↥A)) (i : Fin k ⊕ Fin k) :
    (signedRows z i).natAbs ∈ J ∪ J.image (fun j => H * j) := by
  rcases i with i | i <;> simpa [signedRows] using hA (Subtype.property (_ : ↥A))

/-- Every completion at a defect witnessed on both scales splits into two cubic quadruples. -/
private theorem cube_mixed_completion_count_le {A J : Finset ℕ} {N H : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : 16 * N < H)
    (hA : A ⊆ J ∪ J.image (fun j => H * j)) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let S := (frozenCollisions P A).filter fun z =>
      (cubeScaleMask N (signedRows z)).Nonempty ∧
        (cubeScaleMask N (signedRows z))ᶜ.Nonempty
    (((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
      (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
      (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)).card ≤
      256 * (signedCubeQuadruples N).card ^ 2 := by
  classical
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let S := (frozenCollisions P A).filter fun z =>
    (cubeScaleMask N (signedRows z)).Nonempty ∧ (cubeScaleMask N (signedRows z))ᶜ.Nonempty
  let V := ((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
    (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)
  have hH : N < H := by omega
  let T (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) := cubeScaleMask N (signedRows z)
  let x (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) := cubeScaleBase N H (signedRows z)
  have hC (z) (hz : polynomialSum P z.1 = polynomialSum P z.2) :
      (∑ i ∈ (T z)ᶜ, x z i ^ 3) + (H : ℤ) ^ 3 * (∑ i ∈ T z, x z i ^ 3) = 0 := by
    rw [← cubeScale_sum hJ hH (signedRows z) (signedRows_mem_scales hA z) 3,
      (signedRows_label z).2, sub_eq_zero.mpr hz]
  have hL (z) : (∑ i ∈ (T z)ᶜ, x z i) + (H : ℤ) * (∑ i ∈ T z, x z i) =
      linearSum z.1 - linearSum z.2 := by
    simpa only [pow_one, (signedRows_label z).1] using
      (cubeScale_sum hJ hH (signedRows z) (signedRows_mem_scales hA z) 1).symm
  have hDecode (z) (i) : x z i ≠ 0 ∧ |x z i| ≤ (N : ℤ) ∧
      signedRows z i = if i ∈ T z then (H : ℤ) * x z i else x z i :=
    cubeScale_decode hJ hH (signedRows z) (signedRows_mem_scales hA z) i
  have hPositive (a : ℕ) (ha : a ∈ A) : 0 < a := by
    rcases mem_union.mp (hA ha) with h | h
    · exact (mem_Icc.mp (hJ h)).1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact Nat.mul_pos (by omega) (mem_Icc.mp (hJ hj)).1
  have hCard : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by simp
  have hV : V.card ≤ (signedMixedCubeVectors (ι := Fin 4 ⊕ Fin 4) N).card := by
    apply card_le_card_of_injOn (fun z => (T z, x z))
    · intro z hz
      obtain ⟨hz, hD⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨w, hw, he⟩ := mem_image.mp hD
      change linearSum w.1 - linearSum w.2 = _ at he
      obtain ⟨hw, hHi, hLo⟩ := mem_filter.mp hw
      have hwPoly := (mem_filter.mp hw).2
      have hCross (i j : Fin 4) : w.1 i ≠ w.2 j := by
        intro h
        exact hwPoly.2.1 (i, j) (congrArg Subtype.val h)
      have hOpp (i j) (_ : i ≠ j) (hij : i ∈ T w ↔ j ∈ T w) : x w i + x w j ≠ 0 := by
        intro h
        have hSigned := signedRows_noOpp w hPositive hCross i j
        rw [(hDecode w i).2.2, (hDecode w j).2.2] at hSigned
        by_cases hi : i ∈ T w
        · rw [ite_eq_left hi, ite_eq_left (hij.mp hi), ← mul_add, h, mul_zero] at hSigned
          exact hSigned rfl
        · rw [ite_eq_right hi, ite_eq_right (fun hj => hi (hij.mpr hj)), h] at hSigned
          exact hSigned rfl
      have hCompletion := cube_two_scale_mixed_completion hCard (T w) (T z) (x w) (x z)
        (Nat.cast_nonneg N) (by exact_mod_cast hSep)
        (fun i => ⟨(hDecode w i).1, (hDecode w i).2.1⟩)
        (fun i => ⟨(hDecode z i).1, (hDecode z i).2.1⟩)
        hOpp (hC w hwPoly.1) (hC z (mem_filter.mp hz).2) ((hL w).trans (he.trans (hL z).symm))
        hLo hHi
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr
        (fun i => mem_Icc.mpr (abs_le.mp (hDecode z i).2.1))⟩, hCompletion⟩)
    · intro z _ w _ he
      apply signedRows_injective
      funext i
      rw [(hDecode z i).2.2, (hDecode w i).2.2]
      have hT : T z = T w := congrArg Prod.fst he
      have hx : x z i = x w i := congrFun (congrArg Prod.snd he) i
      rw [hT, hx]
  exact hV.trans (signedMixedCubeVectors_card_le hCard N)

/-- The disjoint-tail contribution from mixed witnesses is bounded by
the count of all mixed completions at their defects. -/
theorem cube_mixed_witness_root_sum_le {A J : Finset ℕ} {N H : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : 16 * N < H)
    (hA : A ⊆ J ∪ J.image (fun j => H * j)) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let S := (frozenCollisions P A).filter fun z =>
      (cubeScaleMask N (signedRows z)).Nonempty ∧
        (cubeScaleMask N (signedRows z))ᶜ.Nonempty
    nonzeroDefectRootSum P S (disjointTailCorrelation P A) ≤
      256 * ((signedCubeQuadruples N).card : ℝ) ^ 2 := by
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let S := (frozenCollisions P A).filter fun z =>
    (cubeScaleMask N (signedRows z)).Nonempty ∧ (cubeScaleMask N (signedRows z))ᶜ.Nonempty
  calc
    _ ≤ ∑ d ∈ defects S, ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0),
        (disjointTailCorrelation P A s : ℝ) := nonzeroDefectRootSum_le_sum P S _
    _ ≤ (((((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
        (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
        (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)).card) : ℝ) := by
      exact_mod_cast sum_defectTailFibers_le_filter P S (defects S) 3 (by decide)
    _ ≤ _ := by exact_mod_cast cube_mixed_completion_count_le hJ hSep hA

theorem cube_mixed_witness_root_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A J : Finset ℕ) (N H : ℕ), 2 ≤ N → J ⊆ Icc 1 N →
      16 * N < H → A ⊆ J ∪ J.image (fun j => H * j) →
      let P : Polynomial ℤ := Polynomial.X ^ 3
      let S := (frozenCollisions P A).filter fun z =>
        (cubeScaleMask N (signedRows z)).Nonempty ∧
          (cubeScaleMask N (signedRows z))ᶜ.Nonempty
      nonzeroDefectRootSum P S (disjointTailCorrelation P A) ≤
        C * (N : ℝ) ^ ε * (N : ℝ) ^ 4 := by
  obtain ⟨C, hC, hQuad⟩ := signedCubeQuadruples_card_le (ε / 2) (by positivity)
  refine ⟨256 * C ^ 2, by positivity, ?_⟩
  intro A J N H hN hJ hSep hA
  refine (cube_mixed_witness_root_sum_le hJ hSep hA).trans ?_
  calc
    _ ≤ 256 * (C * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ 2) ^ 2 := by gcongr; exact hQuad N hN
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N)]
      norm_num [show (ε / 2) * 2 = ε by ring]
      ring

private def pureCubeShift (N k : ℕ) (s : ℤ × ℤ) : Prop :=
  (|s.1| ≤ 3 * (N : ℤ) ∧ |s.2| ≤ 3 * (N : ℤ) ^ 3) ∨
    ((2 : ℤ) ^ k ∣ s.1) ∧ ((2 : ℤ) ^ (3 * k) ∣ s.2)

private instance (N k : ℕ) (s : ℤ × ℤ) : Decidable (pureCubeShift N k s) := by
  unfold pureCubeShift
  infer_instance

private theorem cube_pure_witness_shift {A J : Finset ℕ} {N k : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : N < 2 ^ k)
    (hA : A ⊆ J ∪ J.image (fun j => 2 ^ k * j))
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A))
    (hWeight : polynomialSum (Polynomial.X ^ 3) z.1 = polynomialSum (Polynomial.X ^ 3) z.2)
    (hPure : ¬ ((cubeScaleMask N (signedRows z)).Nonempty ∧
      (cubeScaleMask N (signedRows z))ᶜ.Nonempty)) :
    pureCubeShift N k (tailShift (Polynomial.X ^ 3) (firstPairAndDefect z)) := by
  let T := cubeScaleMask N (signedRows z)
  let P : Polynomial ℤ := Polynomial.X ^ 3
  have hShift : tailShift P (firstPairAndDefect z) =
      (linearSum (tailPair z).1 - linearSum (tailPair z).2,
      polynomialSum P (tailPair z).1 - polynomialSum P (tailPair z).2) := by
    apply Prod.ext
    · simp only [tailShift, firstPairAndDefect, tailPair, linearSum, Fin.sum_univ_succ]
      ring
    · simp only [tailShift, firstPairAndDefect, pairWeightDifference, tailPair, polynomialSum]
      change polynomialSum P z.1 = polynomialSum P z.2 at hWeight
      unfold polynomialSum at hWeight
      rw [Fin.sum_univ_succ (fun i : Fin 4 => P.eval ((z.1 i : ℕ) : ℤ)),
        Fin.sum_univ_succ (fun i : Fin 4 => P.eval ((z.2 i : ℕ) : ℤ))] at hWeight
      linarith only [hWeight]
  change pureCubeShift N k (tailShift P (firstPairAndDefect z))
  rw [hShift]
  by_cases hT : T.Nonempty
  · have hAll (i : Fin 4 ⊕ Fin 4) : i ∈ T := by
      by_contra h
      exact hPure ⟨hT, ⟨i, mem_compl.mpr h⟩⟩
    have hDiv (i : Fin 4 ⊕ Fin 4) : (2 : ℤ) ^ k ∣ signedRows z i := by
      have h := (cubeScale_decode hJ hSep (signedRows z) (signedRows_mem_scales hA z) i).2.2
      rw [ite_eq_left (hAll i)] at h
      exact ⟨_, by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h⟩
    have hLeft (i : Fin 3) : (2 : ℤ) ^ k ∣ ((z.1 i.succ : ℕ) : ℤ) :=
      hDiv (Sum.inl i.succ)
    have hRight (i : Fin 3) : (2 : ℤ) ^ k ∣ ((z.2 i.succ : ℕ) : ℤ) :=
      dvd_neg.mp (hDiv (Sum.inr i.succ))
    right
    dsimp only [linearSum, polynomialSum, tailPair]
    refine ⟨dvd_sub (dvd_sum fun i _ => hLeft i) (dvd_sum fun i _ => hRight i), ?_⟩
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X, Nat.mul_comm 3 k, pow_mul]
    exact dvd_sub (dvd_sum fun i _ => pow_dvd_pow_of_dvd (hLeft i) 3)
      (dvd_sum fun i _ => pow_dvd_pow_of_dvd (hRight i) 3)
  · have hSmall (i : Fin 4 ⊕ Fin 4) : |signedRows z i| ≤ (N : ℤ) := by
      by_contra! h
      exact hT ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hLeft (i : Fin 3) : ((z.1 i.succ : ℕ) : ℤ) ≤ N := by
      simpa [signedRows, abs_of_nonneg (Int.natCast_nonneg _)] using hSmall (Sum.inl i.succ)
    have hRight (i : Fin 3) : ((z.2 i.succ : ℕ) : ℤ) ≤ N := by
      simpa [signedRows, abs_of_nonneg (Int.natCast_nonneg _)] using hSmall (Sum.inr i.succ)
    have hSum (v : Fin 3 → ↥A) (hv : ∀ i, ((v i : ℕ) : ℤ) ≤ N) (m : ℕ) :
        0 ≤ (∑ i, ((v i : ℕ) : ℤ) ^ m) ∧ (∑ i, ((v i : ℕ) : ℤ) ^ m) ≤ 3 * (N : ℤ) ^ m :=
      ⟨sum_nonneg fun _ _ => by positivity, (sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (Int.natCast_nonneg _) (hv i) m)).trans_eq (by simp)⟩
    left
    refine ⟨?_, ?_⟩
    · dsimp only [linearSum]
      rw [abs_le]
      have h1 := hSum (tailPair z).1 hLeft 1
      have h2 := hSum (tailPair z).2 hRight 1
      simp only [pow_one] at h1 h2
      exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
    · simp only [polynomialSum, P, Polynomial.eval_pow, Polynomial.eval_X, abs_le]
      have h1 := hSum (tailPair z).1 hLeft 3
      have h2 := hSum (tailPair z).2 hRight 3
      exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩

set_option maxHeartbeats 4000000 in
/-- Separate the contribution already covered by the small or dilated
shift estimates from the remaining shifts of disjoint mixed witnesses. -/
theorem cube_two_scale_disjoint_root_sum_le {A J : Finset ℕ} {N k : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : 16 * N < 2 ^ k)
    (hA : A ⊆ J ∪ J.image (fun j => 2 ^ k * j)) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    let S := frozenCollisions P A
    let r (s : ℤ × ℤ) := if pureCubeShift N k s then disjointTailCorrelation P A s else 0
    nonzeroDefectRootSum P S (disjointTailCorrelation P A) ≤
      nonzeroDefectRootSum P S r + 256 * ((signedCubeQuadruples N).card : ℝ) ^ 2 := by
  classical
  dsimp only
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let S := frozenCollisions P A
  let W := S.filter fun z =>
    (cubeScaleMask N (signedRows z)).Nonempty ∧ (cubeScaleMask N (signedRows z))ᶜ.Nonempty
  let r (s : ℤ × ℤ) := disjointTailCorrelation P A s
  let e (s : ℤ × ℤ) := if pureCubeShift N k s then r s else 0
  let F (U : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) d :=
    (defectShifts P U d).filter (fun s => s.2 ≠ 0)
  let G d := (F S d).filter (fun s => ¬ pureCubeShift N k s)
  change nonzeroDefectRootSum P S r ≤ nonzeroDefectRootSum P S e + _
  have hG (d : ℤ) : G d ⊆ F W d := by
    intro s hs
    obtain ⟨hs, hn⟩ := mem_filter.mp hs
    obtain ⟨hs, hsNZ⟩ := mem_filter.mp hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    have hMix : z ∈ W := by
      refine mem_filter.mpr ⟨hz, ?_⟩
      by_contra h
      exact hn (cube_pure_witness_shift hJ (by omega) hA z (mem_filter.mp hz).2.1 h)
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hMix, hd⟩)), hsNZ⟩
  have hLayer (d : ℤ) :
      Real.sqrt (∑ s ∈ F S d, (r s : ℝ) ^ 2) ≤
        Real.sqrt (∑ s ∈ F S d, (e s : ℝ) ^ 2) + Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2) := by
    let X : ℝ := ∑ s ∈ F S d, (e s : ℝ) ^ 2
    let Y : ℝ := ∑ s ∈ G d, (r s : ℝ) ^ 2
    have hXY : (∑ s ∈ F S d, (r s : ℝ) ^ 2) = X + Y := by
      dsimp [X, Y, G]
      rw [sum_filter (s := F S d) (p := fun s => ¬ pureCubeShift N k s), ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : pureCubeShift N k s <;> simp [e, h]
    rw [hXY]
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    linarith only [mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)]
  have hOther :
      (∑ d ∈ defects S, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2)) ≤ nonzeroDefectRootSum P W r := by
    have hSub : defects W ⊆ defects S := image_subset_image (filter_subset _ _)
    rw [show (∑ d ∈ defects S, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2)) =
        ∑ d ∈ defects W, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2) by
      symm
      apply sum_subset hSub
      intro d _ hd
      have hEmpty : G d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s hs
        obtain ⟨a, ha, _⟩ := mem_image.mp (mem_filter.mp (hG d hs)).1
        obtain ⟨z, hz, _⟩ := mem_image.mp ha
        exact hd (mem_image.mpr ⟨z, (mem_filter.mp hz).1, mem_singleton.mp (mem_filter.mp hz).2⟩)
      simp [hEmpty]]
    change (∑ d ∈ defects W, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2)) ≤
      ∑ d ∈ defects W, Real.sqrt (∑ s ∈ F W d, (r s : ℝ) ^ 2)
    exact sum_le_sum fun d _ => Real.sqrt_le_sqrt
      (sum_le_sum_of_subset_of_nonneg (hG d) fun _ _ _ => sq_nonneg _)
  have hMixed := cube_mixed_witness_root_sum_le hJ hSep hA
  change nonzeroDefectRootSum P W r ≤ _ at hMixed
  calc
    nonzeroDefectRootSum P S r ≤
      nonzeroDefectRootSum P S e + ∑ d ∈ defects S, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2) := by
      change (∑ d ∈ defects S, Real.sqrt (∑ s ∈ F S d, (r s : ℝ) ^ 2)) ≤
        (∑ d ∈ defects S, Real.sqrt (∑ s ∈ F S d, (e s : ℝ) ^ 2)) +
          ∑ d ∈ defects S, Real.sqrt (∑ s ∈ G d, (r s : ℝ) ^ 2)
      rw [← sum_add_distrib]
      exact sum_le_sum (fun d _ => hLayer d)
    _ ≤ _ := add_le_add le_rfl (hOther.trans hMixed)

/-- The full disjoint-tail norm is bounded by the pure-shift energy
and an unconditional fourth-power bound for the mixed shifts. -/
theorem cube_two_scale_disjoint_root_sum_with_pure_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A J : Finset ℕ) (N k : ℕ), 2 ≤ N → J ⊆ Icc 1 N →
      16 * N < 2 ^ k → A ⊆ J ∪ J.image (fun j => 2 ^ k * j) →
      let P : Polynomial ℤ := Polynomial.X ^ 3
      let S := frozenCollisions P A
      let r (s : ℤ × ℤ) := if pureCubeShift N k s then disjointTailCorrelation P A s else 0
      nonzeroDefectRootSum P S (disjointTailCorrelation P A) ≤
        Real.sqrt ((18 * (N : ℝ) + 2) * ∑ d ∈ defects S,
          ∑ s ∈ (defectShifts P S d).filter (fun s => s.2 ≠ 0), (r s : ℝ) ^ 2) +
          C * (N : ℝ) ^ ε * (N : ℝ) ^ 4 := by
  obtain ⟨C, hC, hQuad⟩ := signedCubeQuadruples_card_le (ε / 2) (by positivity)
  refine ⟨256 * C ^ 2, by positivity, ?_⟩
  intro A J N k hN hJ hSep hA
  dsimp only
  have hBox : A ⊆ Icc 1 (2 ^ k * N) := by
    intro a ha
    rcases mem_union.mp (hA ha) with h | h
    · obtain ⟨h1, hN'⟩ := mem_Icc.mp (hJ h)
      exact mem_Icc.mpr ⟨h1, hN'.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      obtain ⟨h1, hN'⟩ := mem_Icc.mp (hJ hj)
      exact mem_Icc.mpr ⟨Nat.mul_pos (by positivity) h1, Nat.mul_le_mul_left _ hN'⟩
  refine (cube_two_scale_disjoint_root_sum_le hJ hSep hA).trans ?_
  apply add_le_add
  · apply cube_root_sum_le_of_small_or_dilated_shifts _ N k hBox
    intro s hs
    by_contra h
    exact hs (ite_eq_right h)
  · calc
      _ ≤ 256 * (C * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ 2) ^ 2 := by gcongr; exact hQuad N hN
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N)]
        norm_num [show (ε / 2) * 2 = ε by ring]
        ring

private theorem defect_parts {A : Finset ℕ} (P : Polynomial ℤ)
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (D : Finset ℤ) (r : ℤ × ℤ → ℕ) :
    let I := defectLayer S D
    let O := S.filter (fun z => (firstPairAndDefect z).2 ∉ D)
    defects I = (defects S).filter (· ∈ D) ∧
    defects O = (defects S).filter (· ∉ D) ∧
    nonzeroDefectRootSum P S r =
      nonzeroDefectRootSum P I r + nonzeroDefectRootSum P O r := by
  dsimp only
  have hImage (p : ℤ → Prop) [DecidablePred p] :
      defects (S.filter (fun z => p (firstPairAndDefect z).2)) = (defects S).filter p := by
    ext d
    simp only [defects, mem_image, mem_filter]
    constructor
    · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hp⟩
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      exact ⟨z, ⟨hz, hp⟩, rfl⟩
  have hShifts (p : ℤ → Prop) [DecidablePred p] (d : ℤ) (hd : p d) :
      defectShifts P (S.filter (fun z => p (firstPairAndDefect z).2)) d =
        defectShifts P S d := by
    unfold defectShifts
    congr 2
    ext z
    simp only [defectLayer, mem_filter, mem_singleton]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hd⟩, h.2⟩⟩
  refine ⟨hImage (· ∈ D), hImage (· ∉ D), ?_⟩
  unfold nonzeroDefectRootSum
  rw [show defectLayer S D = S.filter (fun z => (firstPairAndDefect z).2 ∈ D) from rfl,
    hImage (· ∈ D), hImage (· ∉ D), ← sum_filter_add_sum_filter_not (s := defects S) (p := (· ∈ D))]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    rw [hShifts (· ∈ D) d (mem_filter.mp hd).2]
  · refine sum_congr rfl fun d hd => ?_
    rw [hShifts (· ∉ D) d (mem_filter.mp hd).2]

/-- Localize the disjoint three-coordinate collisions by their linear
defects and apply Cauchy–Schwarz only on those layers. -/
theorem singleCancellation_root_le_of_triple_defect_support
    (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (D : Finset ℤ)
    {B : ℝ} (hB : ∀ s : ℤ × ℤ, ((disjointTailFiber P A 2 s).card : ℝ) ≤ B)
    (hD : ∀ z : (Fin 3 → ↥A) × (Fin 3 → ↥A),
      polynomialSum P z.1 = polynomialSum P z.2 → (∀ i j, z.1 i ≠ z.2 j) →
      linearSum z.1 - linearSum z.2 ∈ D) :
    nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
      9 * (A.card : ℝ) * Real.sqrt (D.card * B * polynomialCollisionCount P A 3) +
        81 * (A.card : ℝ) ^ 2 * polynomialCollisionCount P A 2 := by
  classical
  let I := defectLayer S D
  let O := S.filter (fun z => (firstPairAndDefect z).2 ∉ D)
  obtain ⟨hI, hO, hSplit⟩ := defect_parts P S D (singleCancellationCorrelation P A)
  change defects I = _ at hI
  change defects O = _ at hO
  change _ = nonzeroDefectRootSum P I _ + nonzeroDefectRootSum P O _ at hSplit
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  have hICard : (defects I).card ≤ D.card := by
    rw [hI]
    exact card_le_card fun d hd => (mem_filter.mp hd).2
  have hIn := (singleCancellation_nonzero_root_le_of_disjointPair_bound P I hB).trans
    (show 9 * (A.card : ℝ) * Real.sqrt ((defects I).card * B * polynomialCollisionCount P A 3) ≤
      9 * (A.card : ℝ) * Real.sqrt (D.card * B * polynomialCollisionCount P A 3) by gcongr)
  let T := ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
    (fun z => linearSum z.1 - linearSum z.2 ∈ defects O)
  have hT : T.card ≤ 9 * A.card * polynomialCollisionCount P A 2 := by
    refine (card_le_card ?_).trans (sharedTripleCollisionCount_le P A)
    intro z hz
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    have hW := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, hW, ?_⟩
    by_contra! h
    rw [hO] at hd
    exact (mem_filter.mp hd).2 (hD z hW h)
  have hOut : nonzeroDefectRootSum P O (singleCancellationCorrelation P A) ≤
      81 * (A.card : ℝ) ^ 2 * polynomialCollisionCount P A 2 := by
    refine (nonzeroDefectRootSum_le_sum P O _).trans ?_
    have hCount : (∑ d ∈ defects O, ∑ s ∈ (defectShifts P O d).filter (fun s => s.2 ≠ 0),
        singleCancellationCorrelation P A s) ≤ 9 * A.card * (9 * A.card * polynomialCollisionCount P A 2) := by
      refine (sum_le_sum fun d _ => sum_le_sum fun s _ => singleCancellationCorrelation_le P A s).trans ?_
      simp only [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_defectTailFibers_le_filter P O (defects O) 2
        (by decide)).trans hT)
    have h := show (↑(∑ d ∈ defects O, ∑ s ∈ (defectShifts P O d).filter (fun s => s.2 ≠ 0),
        singleCancellationCorrelation P A s) : ℝ) ≤
          9 * (A.card : ℝ) * (9 * (A.card : ℝ) * polynomialCollisionCount P A 2) by exact_mod_cast hCount
    push_cast at h ⊢
    convert h using 1
    ring
  rw [hSplit]
  exact add_le_add hIn hOut

private def twoScaleTripleDefects (N H : ℕ) : Finset ℤ :=
  let D := Icc (-6 * (N : ℤ)) (6 * (N : ℤ))
  D ∪ D.image (fun j => (H : ℤ) * j)

private theorem cube_disjoint_triple_defect_mem {A J : Finset ℕ} {N H : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : 16 * N < H)
    (hA : A ⊆ J ∪ J.image (fun j => H * j))
    (z : (Fin 3 → ↥A) × (Fin 3 → ↥A))
    (hP : polynomialSum (Polynomial.X ^ 3) z.1 = polynomialSum (Polynomial.X ^ 3) z.2)
    (hCross : ∀ i j, z.1 i ≠ z.2 j) :
    linearSum z.1 - linearSum z.2 ∈ twoScaleTripleDefects N H := by
  let w := signedRows z
  let T := cubeScaleMask N w
  let x := cubeScaleBase N H w
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have hH : N < H := by omega
  have hH' : (0 : ℤ) < H := by exact_mod_cast (show 0 < H by omega)
  have hSepCube : 6 * (N : ℤ) ^ 3 < (H : ℤ) ^ 3 := by
    have hSep' : (16 : ℤ) * N < H := by exact_mod_cast hSep
    have h := pow_lt_pow_left₀ hSep' (by positivity : (0 : ℤ) ≤ 16 * N)
      (by decide : (3 : ℕ) ≠ 0)
    nlinarith only [h, show 0 ≤ (N : ℤ) ^ 3 by positivity]
  have hDec (i) : x i ≠ 0 ∧ |x i| ≤ (N : ℤ) ∧
      w i = if i ∈ T then (H : ℤ) * x i else x i :=
    cubeScale_decode hJ hH w (signedRows_mem_scales hA z) i
  have hS : (∑ i ∈ Tᶜ, x i ^ 3) + (H : ℤ) ^ 3 * (∑ i ∈ T, x i ^ 3) = 0 := by
    rw [← cubeScale_sum hJ hH w (signedRows_mem_scales hA z) 3]
    exact (signedRows_label z).2.trans (sub_eq_zero.mpr hP)
  have hCard : Tᶜ.card + T.card = 6 := by
    rw [card_compl_add_card]
    simp
  have hSize (U : Finset (Fin 3 ⊕ Fin 3)) (k : ℕ) :
      |∑ i ∈ U, x i ^ k| ≤ 6 * (N : ℤ) ^ k := by
    refine (abs_sum_pow_le_card_mul U x (fun i _ => (hDec i).2.1) k).trans ?_
    have hC : U.card ≤ 6 := by simpa using card_le_univ U
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (pow_nonneg hN _)
  obtain ⟨hLo, hHi⟩ := split_cube_balance hH' ((hSize Tᶜ 3).trans_lt hSepCube) hS
  have hPositive (a : ℕ) (ha : a ∈ A) : 0 < a := by
    rcases mem_union.mp (hA ha) with h | h
    · exact (mem_Icc.mp (hJ h)).1
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact Nat.mul_pos (by omega) (mem_Icc.mp (hJ hj)).1
  have hBlock (U : Finset (Fin 3 ⊕ Fin 3)) (hU : ∀ i ∈ U, ∀ j ∈ U, i ∈ T ↔ j ∈ T)
      (hC : ∑ i ∈ U, x i ^ 3 = 0) : U = ∅ ∨ 4 ≤ U.card := by
    rcases signed_cube_block_size U x (fun i _ => (hDec i).1) hC with h | h | h
    · exact Or.inl (card_eq_zero.mp h)
    · obtain ⟨i, hi, j, hj, _, hsum, _⟩ := signed_cube_block_two x h hC
      have hNot : w i + w j ≠ 0 := signedRows_noOpp z hPositive hCross i j
      rw [(hDec i).2.2, (hDec j).2.2] at hNot
      by_cases hTi : i ∈ T
      · rw [ite_eq_left hTi, ite_eq_left ((hU i hi j hj).mp hTi), ← mul_add, hsum, mul_zero] at hNot
        exact (hNot rfl).elim
      · rw [ite_eq_right hTi, ite_eq_right (fun hTj => hTi ((hU i hi j hj).mpr hTj)), hsum] at hNot
        exact (hNot rfl).elim
    · exact Or.inr h
  have hL := hBlock Tᶜ (fun _ hi _ hj => ⟨fun h => (mem_compl.mp hi h).elim,
    fun h => (mem_compl.mp hj h).elim⟩) hLo
  have hU := hBlock T (fun _ hi _ hj => ⟨fun _ => hj, fun _ => hi⟩) hHi
  have hLin : linearSum z.1 - linearSum z.2 = (∑ i ∈ Tᶜ, x i) + H * (∑ i ∈ T, x i) := by
    rw [← (signedRows_label z).1]
    simpa only [pow_one] using cubeScale_sum hJ hH w (signedRows_mem_scales hA z) 1
  have hRange (U : Finset (Fin 3 ⊕ Fin 3)) :
      (∑ i ∈ U, x i) ∈ Icc (-6 * (N : ℤ)) (6 * (N : ℤ)) := by
    have h : |∑ i ∈ U, x i| ≤ 6 * (N : ℤ) := by simpa only [pow_one] using hSize U 1
    exact mem_Icc.mpr (by simpa only [neg_mul] using abs_le.mp h)
  rw [hLin]
  rcases hL with hL | hL
  · rw [hL, sum_empty, zero_add]
    exact mem_union_right _ (mem_image_of_mem _ (hRange T))
  · rcases hU with hU | hU
    · have hEmpty : ∑ i ∈ T, x i = 0 := by simp [hU]
      rw [hEmpty, mul_zero, add_zero]
      exact mem_union_left _ (hRange Tᶜ)
    · omega

theorem cube_two_scale_singleCancellation_root_le {A J : Finset ℕ} {N H : ℕ}
    (hJ : J ⊆ Icc 1 N) (hSep : 16 * N < H)
    (hA : A ⊆ J ∪ J.image (fun j => H * j))
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) {B : ℝ}
    (hB : ∀ s : ℤ × ℤ, ((disjointTailFiber (Polynomial.X ^ 3) A 2 s).card : ℝ) ≤ B) :
    let P : Polynomial ℤ := Polynomial.X ^ 3
    nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
      9 * (A.card : ℝ) * Real.sqrt ((24 * (N : ℝ) + 2) * B * polynomialCollisionCount P A 3) +
        81 * (A.card : ℝ) ^ 2 * polynomialCollisionCount P A 2 := by
  dsimp only
  have hD : (twoScaleTripleDefects N H).card ≤ 24 * N + 2 := by
    let D := Icc (-6 * (N : ℤ)) (6 * (N : ℤ))
    change (D ∪ D.image (fun j => (H : ℤ) * j)).card ≤ _
    have hCard : D.card = 12 * N + 1 := by
      dsimp [D]
      rw [Int.card_Icc]
      omega
    exact (card_union_le D _).trans (by
      have hImage : (D.image (fun j => (H : ℤ) * j)).card ≤ D.card := card_image_le
      omega)
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  refine (singleCancellation_root_le_of_triple_defect_support (Polynomial.X ^ 3) S
    (twoScaleTripleDefects N H) hB (cube_disjoint_triple_defect_mem hJ hSep hA)).trans ?_
  have hCast : ((twoScaleTripleDefects N H).card : ℝ) ≤ 24 * (N : ℝ) + 2 := by exact_mod_cast hD
  gcongr

private theorem polynomialCollisionCount_three_le_fourth (P : Polynomial ℤ) (A : Finset ℕ) :
    polynomialCollisionCount P A 3 ≤ A.card ^ 2 * polynomialCollisionCount P A 2 := by
  classical
  let X := ↥A × ↥A
  let T := (univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  let f (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) : X := (z.1 0, z.2 0)
  have hMaps : ∀ z ∈ T, f z ∈ (univ : Finset X) := fun _ _ => mem_univ _
  have hFiber (p : X) :
      (T.filter (fun z => f z = p)).card ≤ polynomialCollisionCount P A 2 := by
    let s := pairWeightDifference P p
    let U := (univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => polynomialSum P z.1 = polynomialSum P z.2 + s)
    have hBound : U.card ≤ polynomialCollisionCount P A 2 := by
      convert Conjectures.Goldbach.PatternAutocorrelation.shifted_le_diagonal
        (polynomialSum P (A := A) (n := 2)) (fun d => d + s)
        (fun _ _ h => add_right_cancel h) using 1 <;>
          (apply congrArg Finset.card; ext z; simp [U])
    refine (card_le_card_of_injOn (fun z => (fun i : Fin 2 => z.1 i.succ,
      fun i : Fin 2 => z.2 i.succ)) ?_ ?_).trans hBound
    · intro z hz
      obtain ⟨hz, hp⟩ := mem_filter.mp (mem_coe.mp hz)
      have h := (mem_filter.mp hz).2
      have hp1 : z.1 0 = p.1 := congrArg Prod.fst hp
      have hp2 : z.2 0 = p.2 := congrArg Prod.snd hp
      unfold polynomialSum at h
      rw [Fin.sum_univ_succ (fun i : Fin 3 => P.eval ((z.1 i : ℕ) : ℤ)),
        Fin.sum_univ_succ (fun i : Fin 3 => P.eval ((z.2 i : ℕ) : ℤ)), hp1, hp2] at h
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      simp only [polynomialSum, s, pairWeightDifference]
      linarith only [h]
    · intro z hz w hw he
      have h0 := (mem_filter.mp (mem_coe.mp hz)).2.trans ((mem_filter.mp (mem_coe.mp hw)).2.symm)
      apply Prod.ext <;> funext i
      · exact Fin.cases (congrArg Prod.fst h0) (fun j => congrArg (fun v => v.1 j) he) i
      · exact Fin.cases (congrArg Prod.snd h0) (fun j => congrArg (fun v => v.2 j) he) i
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise hMaps]
  calc
    _ ≤ ∑ _ : X, polynomialCollisionCount P A 2 := sum_le_sum (fun p _ => hFiber p)
    _ = _ := by simp [X, Fintype.card_prod, sq]

set_option maxHeartbeats 1000000 in
private theorem cubic_eval_abs_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {M : ℕ} (hM : 2 ≤ M) {x : ℤ} (hx : |x| ≤ 3 * (M : ℤ)) :
    |P.eval x| ≤ (|P.coeff 3| * 27 + |P.coeff 2| * 9 + |P.coeff 1| * 3 + |P.coeff 0|) *
      (M : ℤ) ^ 3 := by
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hPow (m : ℕ) (hm : m ≤ 3) : |x ^ m| ≤ (3 : ℤ) ^ m * (M : ℤ) ^ 3 := by
    rw [abs_pow]
    calc
      |x| ^ m ≤ (3 * (M : ℤ)) ^ m := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ ≤ (3 : ℤ) ^ m * (M : ℤ) ^ 3 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM' hm) (by positivity)
  rw [cubic_eval_expansion P hP]
  calc
    _ ≤ |P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x| + |P.coeff 0| :=
      abs_add_le _ _
    _ ≤ |P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2| + |P.coeff 1 * x| + |P.coeff 0| := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |P.coeff 3 * x ^ 3| + |P.coeff 2 * x ^ 2| + |P.coeff 1 * x| + |P.coeff 0| := by
      exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by
      simp only [abs_mul, add_mul]
      have h3 := mul_le_mul_of_nonneg_left (hPow 3 (by decide)) (abs_nonneg (P.coeff 3))
      have h2 := mul_le_mul_of_nonneg_left (hPow 2 (by decide)) (abs_nonneg (P.coeff 2))
      have h1 := mul_le_mul_of_nonneg_left (hPow 1 (by decide)) (abs_nonneg (P.coeff 1))
      have h0 := le_mul_of_one_le_right (abs_nonneg (P.coeff 0)) (one_le_pow₀ hM' (n := 3))
      change |P.coeff 3| * |x ^ 3| ≤ |P.coeff 3| * (27 * (M : ℤ) ^ 3) at h3
      change |P.coeff 2| * |x ^ 2| ≤ |P.coeff 2| * (9 * (M : ℤ) ^ 3) at h2
      simp only [pow_one] at h1
      nlinarith only [h3, h2, h1, h0]

set_option maxHeartbeats 4000000 in
theorem disjointPairFiber_uniform (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ s : ℤ × ℤ, ((disjointTailFiber P A 2 s).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) := by
  classical
  let K : ℤ := |P.coeff 3| * 27 + |P.coeff 2| * 9 + |P.coeff 1| * 3 + |P.coeff 0|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hDiv⟩ := CubicDivisor.uniform (6 * K.natAbs) ε hε
  let Z : ℕ := 2 * (P.coeff 2).natAbs + 1
  refine ⟨C + Z, by positivity, ?_⟩
  intro M hM A hA s
  by_cases hNonempty : (disjointTailFiber P A 2 s).Nonempty
  · obtain ⟨v, hv⟩ := hNonempty
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2
    have hLin := congrArg Prod.fst hv'
    have hPoly := congrArg Prod.snd hv'
    have hEntry (a : ↥A) : (0 : ℤ) ≤ (a : ℕ) ∧ ((a : ℕ) : ℤ) ≤ M :=
      ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (mem_Icc.mp (hA a.property)).2⟩
    simp only [linearSum, Fin.sum_univ_two, Prod.fst_add] at hLin
    simp only [polynomialSum, Fin.sum_univ_two, Prod.snd_add] at hPoly
    have hLinBound : |s.1| ≤ 2 * (M : ℤ) := by
      rw [abs_le]
      constructor <;> linarith only [hLin, (hEntry (v.1 0)).1, (hEntry (v.1 0)).2,
        (hEntry (v.1 1)).1, (hEntry (v.1 1)).2, (hEntry (v.2 0)).1, (hEntry (v.2 0)).2,
        (hEntry (v.2 1)).1, (hEntry (v.2 1)).2]
    have hEval (a : ↥A) : |P.eval ((a : ℕ) : ℤ)| ≤ K * (M : ℤ) ^ 3 := by
      apply cubic_eval_abs_le P hP hM
      rw [abs_of_nonneg (hEntry a).1]
      linarith only [(hEntry a).2, show (0 : ℤ) ≤ M by positivity]
    have hPolyBound : |s.2| ≤ 4 * (K * (M : ℤ) ^ 3) := by
      rw [abs_le]
      constructor <;> linarith only [hPoly, (abs_le.mp (hEval (v.1 0))).1,
        (abs_le.mp (hEval (v.1 0))).2, (abs_le.mp (hEval (v.1 1))).1,
        (abs_le.mp (hEval (v.1 1))).2, (abs_le.mp (hEval (v.2 0))).1,
        (abs_le.mp (hEval (v.2 0))).2, (abs_le.mp (hEval (v.2 1))).1,
        (abs_le.mp (hEval (v.2 1))).2]
    have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
    have hSize (a : ↥A) : (pairCompletionProduct P s (a : ℕ)).natAbs ≤ 6 * K.natAbs * M ^ 3 := by
      have hArg : |((a : ℕ) : ℤ) - s.1| ≤ 3 * (M : ℤ) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hEntry a).1]; linarith only [(hEntry a).2, hLinBound])
      have hg : |pairCompletionProduct P s (a : ℕ)| ≤ 6 * K * (M : ℤ) ^ 3 := by
        let u := P.eval ((a : ℕ) : ℤ)
        let w := P.eval (((a : ℕ) : ℤ) - s.1)
        have hw : |w| ≤ K * (M : ℤ) ^ 3 := cubic_eval_abs_le P hP hM hArg
        change |s.2 - u + w| ≤ _
        calc
          _ ≤ |s.2 - u| + |w| := abs_add_le _ _
          _ ≤ |s.2| + |u| + |w| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ _ := by have hu : |u| ≤ K * (M : ℤ) ^ 3 := hEval a
                      linarith only [hPolyBound, hu, hw]
      exact_mod_cast (show ((pairCompletionProduct P s (a : ℕ)).natAbs : ℤ) ≤
        6 * (K.natAbs : ℤ) * (M : ℤ) ^ 3 by
          simpa only [Int.natCast_natAbs, abs_of_nonneg hK] using hg)
    refine (Nat.cast_le.mpr (disjointPairFiber_le_divisors P hP s)).trans ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ : ↥A, (C + Z) * (M : ℝ) ^ ε := by
        refine sum_le_sum fun a _ => ?_
        dsimp only
        split_ifs
        · change (Z : ℝ) ≤ _
          exact (le_add_of_nonneg_left hC.le).trans (le_mul_of_one_le_right (by positivity) hMε)
        · push_cast
          let V := pairCompletionProduct P s (a : ℕ)
          have h : ((Taskdda5bdAux.sdiv V).card : ℝ) ≤ ((2 * V.natAbs.divisors.card : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Taskdda5bdAux.card_sdiv_le V)
          refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans ?_
          push_cast
          exact (hDiv M hM _ (hSize a)).trans (by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
      _ = _ := by simp [mul_comm, mul_left_comm]
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, card_empty, Nat.cast_zero]
    positivity

private def rowGap (P : Polynomial ℤ) {A : Finset ℕ} {k : ℕ}
    (z : (Fin k → ↥A) × (Fin k → ↥A)) : ℤ :=
  polynomialSum P z.1 - polynomialSum P z.2

/-- Split each row after its first block and reverse the two remaining tails. -/
private theorem collisionCount_split (P : Polynomial ℤ) (A : Finset ℕ) (k l : ℕ) :
    polynomialCollisionCount P A (k + l) =
      (univ.filter (fun z : ((Fin k → ↥A) × (Fin k → ↥A)) × ((Fin l → ↥A) × (Fin l → ↥A)) =>
        rowGap P z.1 = rowGap P z.2)).card := by
  classical
  symm
  let join := @Fin.appendEquiv ↥A k l
  let e := (Equiv.prodCongr (Equiv.refl ((Fin k → ↥A) × (Fin k → ↥A)))
    (Equiv.prodComm (Fin l → ↥A) (Fin l → ↥A))).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr join join))
  apply card_equiv e
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [mem_filter, mem_univ, true_and]
  change polynomialSum P a - polynomialSum P b = polynomialSum P c - polynomialSum P d ↔
    polynomialSum P (Fin.append a d) = polynomialSum P (Fin.append b c)
  have append_sum (u : Fin k → ↥A) (v : Fin l → ↥A) :
      polynomialSum P (Fin.append u v) = polynomialSum P u + polynomialSum P v := by
    simp [polynomialSum, Fin.sum_univ_add]
  rw [append_sum, append_sum]
  omega

private theorem mixed_fiber_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℤ) (g : β → ℤ) (T : Finset ℤ) (hf : ∀ x, f x ∈ T) :
    (univ.filter (fun z : α × β => f z.1 = g z.2)).card =
      ∑ t ∈ T, (univ.filter (fun x => f x = t)).card * (univ.filter (fun y => g y = t)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun z : α × β => f z.1) (t := T) (fun z _ => hf z.1)]
  apply sum_congr rfl
  intro t _
  rw [← card_product]
  apply congrArg card
  ext z
  simp only [mem_filter, mem_product, mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩

/-- Cauchy–Schwarz on the polynomial differences of a single coordinate and of a pair. -/
theorem polynomialCollisionCount_three_sq_le (P : Polynomial ℤ) (A : Finset ℕ) :
    polynomialCollisionCount P A 3 ^ 2 ≤
      polynomialCollisionCount P A 2 * polynomialCollisionCount P A 4 := by
  classical
  let f := rowGap P (A := A) (k := 1)
  let g := rowGap P (A := A) (k := 2)
  let T := univ.image f ∪ univ.image g
  have hf (x) : f x ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hg (x) : g x ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  rw [collisionCount_split P A 1 2, collisionCount_split P A 1 1, collisionCount_split P A 2 2,
    mixed_fiber_card f g T hf, mixed_fiber_card f f T hf, mixed_fiber_card g g T hg]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq T
    (fun t => (univ.filter (fun x => f x = t)).card)
    (fun t => (univ.filter (fun y => g y = t)).card)

/-- The discarded part of the sixth moment consists of a shared coordinate
or an equal linear sum. Both have cubic order on every support. -/
theorem polynomialCollisionCount_three_le_disjoint_add (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (polynomialCollisionCount P A 3 : ℝ) ≤ disjointTripleDefectCount P A +
        C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 := by
  classical
  obtain ⟨C₁, hc₁, hPair⟩ := pairWeightEnergy_le P hP.ge η hη
  obtain ⟨C₂, hc₂, hTail⟩ := tailCorrelation_le P hP η hη
  refine ⟨9 * C₁ + C₂, by positivity, ?_⟩
  intro M hM A hA
  let T := (univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  let U := T.filter (fun z => ∀ i j, z.1 i ≠ z.2 j)
  have hs := card_filter_add_card_filter_not (s := T) (fun z => ∀ i j, z.1 i ≠ z.2 j)
  have hd := card_filter_add_card_filter_not (s := U) (fun z => linearSum z.1 ≠ linearSum z.2)
  have hShared : (T.filter (fun z => ¬ ∀ i j, z.1 i ≠ z.2 j)).card ≤
      9 * A.card * polynomialCollisionCount P A 2 := by
    simpa [T, filter_filter, and_assoc] using sharedTripleCollisionCount_le P A
  have hZero : (U.filter (fun z => ¬ linearSum z.1 ≠ linearSum z.2)).card ≤ tailCorrelation P A 0 := by
    apply card_le_card
    intro z hz
    obtain ⟨hu, he⟩ := mem_filter.mp hz
    have hw := (mem_filter.mp (mem_filter.mp hu).1).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [add_zero]; exact Prod.ext (not_not.mp he) hw⟩
  have hFull : (U.filter (fun z => linearSum z.1 ≠ linearSum z.2)).card = disjointTripleDefectCount P A := by
    simp [U, T, disjointTripleDefectCount, filter_filter]
  have hNat : polynomialCollisionCount P A 3 ≤ disjointTripleDefectCount P A +
      9 * A.card * polynomialCollisionCount P A 2 + tailCorrelation P A 0 := by
    change T.card ≤ _
    change U.card + _ = _ at hs
    omega
  have h4 := (Nat.cast_le (α := ℝ)).mpr (polynomialCollisionCount_two_le_pairWeightEnergy P A)
  calc
    _ ≤ (disjointTripleDefectCount P A : ℝ) + 9 * A.card * polynomialCollisionCount P A 2 +
        tailCorrelation P A 0 := by exact_mod_cast hNat
    _ ≤ disjointTripleDefectCount P A + 9 * (A.card : ℝ) *
        (C₁ * (M : ℝ) ^ η * (A.card : ℝ) ^ 2) + C₂ * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 := by
      gcongr
      · exact h4.trans (hPair M hM A hA)
      · exact hTail M hM A hA 0
    _ = _ := by ring

theorem polynomialCollisionCount_three_le_sqrt_difference (P : Polynomial ℤ)
    (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (polynomialCollisionCount P A 3 : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 *
        Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card := by
  obtain ⟨B, hB, hFour⟩ := pairWeightEnergy_le P hP η hη
  obtain ⟨E, hE, hEight⟩ := polynomialCollisionCount_four_le_difference P hP η hη
  refine ⟨Real.sqrt (B * E), Real.sqrt_pos_of_pos (mul_pos hB hE), ?_⟩
  intro M hM A hA
  let Δ : ℝ := (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card
  have hΔ : 0 ≤ Δ := Nat.cast_nonneg _
  have h4 := (Nat.cast_le (α := ℝ)).mpr (polynomialCollisionCount_two_le_pairWeightEnergy P A)
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  calc
    _ ≤ (polynomialCollisionCount P A 2 : ℝ) * polynomialCollisionCount P A 4 := by
      exact_mod_cast polynomialCollisionCount_three_sq_le P A
    _ ≤ (B * (M : ℝ) ^ η * (A.card : ℝ) ^ 2) *
        (E * (M : ℝ) ^ η * Δ * (A.card : ℝ) ^ 4) :=
      mul_le_mul (h4.trans (hFour M hM A hA)) (hEight M hM A hA) (Nat.cast_nonneg _) (by positivity)
    _ = (Real.sqrt (B * E) * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 * Real.sqrt Δ) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hΔ, Real.sq_sqrt (mul_nonneg hB.le hE.le)]
      ring

private theorem triple_with_repeat {α : Type*} [DecidableEq α] (f : Fin 3 → α)
    (hf : ¬ Function.Injective f) :
    ∃ i : Fin 3, ∃ a : α, (fun j => if j = i then f i else a) = f := by
  by_cases h₁ : f 0 = f 1
  · refine ⟨2, f 0, ?_⟩
    funext j
    fin_cases j <;> simp [h₁]
  by_cases h₂ : f 0 = f 2
  · refine ⟨1, f 0, ?_⟩
    funext j
    fin_cases j <;> simp [h₂]
  by_cases h₃ : f 1 = f 2
  · refine ⟨0, f 1, ?_⟩
    funext j
    fin_cases j <;> simp [h₃]
  exact (hf (by intro i j he; fin_cases i <;> fin_cases j <;> simp_all)).elim

/-- After marking a repeated value on one side, the four free entries
form a shifted correlation of pair sums and differences. -/
private theorem repeated_left_triples_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
      polynomialSum P z.1 = polynomialSum P z.2 ∧ ¬ Function.Injective z.1)).card ≤
        3 * A.card * pairWeightEnergy P A := by
  classical
  let w (a : ↥A) := P.eval ((a : ℕ) : ℤ)
  let f (p : ↥A × ↥A) := w p.1 - w p.2
  let g (a : ↥A) (p : ↥A × ↥A) := w p.1 + w p.2 - 2 * w a
  let Q (a : ↥A) := univ.filter (fun z : (↥A × ↥A) × (↥A × ↥A) => f z.1 = g a z.2)
  have hQ (a : ↥A) : (Q a).card ≤ pairWeightEnergy P A := by
    let T := univ.image f ∪ univ.image (g a)
    have hf (x) : f x ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
    have hg (x) : g a x ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
    have eF : (univ.filter (fun z : (↥A × ↥A) × (↥A × ↥A) => f z.1 = f z.2)).card =
        pairWeightEnergy P A := by
      apply congrArg card
      ext z
      simp only [mem_filter, mem_univ, true_and]
      change w z.1.1 - w z.1.2 = w z.2.1 - w z.2.2 ↔ w z.1.2 - w z.1.1 = w z.2.2 - w z.2.1
      omega
    have eG : (univ.filter (fun z : (↥A × ↥A) × (↥A × ↥A) => g a z.1 = g a z.2)).card =
        pairWeightEnergy P A := by
      apply card_equiv ((Equiv.prodProdProdComm ↥A ↥A ↥A ↥A).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))
      rintro ⟨⟨b, c⟩, d, e⟩
      simp only [mem_filter, mem_univ, true_and]
      change w b + w c - 2 * w a = w d + w e - 2 * w a ↔ w d - w b = w c - w e
      omega
    rw [mixed_fiber_card f f T hf] at eF
    rw [mixed_fiber_card (g a) (g a) T hg] at eG
    have hCS := sum_mul_sq_le_sq_mul_sq T (fun t => (univ.filter (fun x => f x = t)).card)
      (fun t => (univ.filter (fun x => g a x = t)).card)
    change (univ.filter _).card ≤ _
    rw [mixed_fiber_card f (g a) T hf]
    simp only [sq] at hCS
    rw [eF, eG] at hCS
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa only [sq] using hCS)
  let ins (i : Fin 3) (a : ↥A) (u : (↥A × ↥A) × (↥A × ↥A)) :
      (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (fun j => if j = i then u.1.1 else a, ![u.1.2, u.2.1, u.2.2])
  let C (i : Fin 3) (a : ↥A) := (Q a).image (ins i a)
  have hSub : (univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
      polynomialSum P z.1 = polynomialSum P z.2 ∧ ¬ Function.Injective z.1)) ⊆
      univ.biUnion (fun i => univ.biUnion (C i)) := by
    intro z hz
    obtain ⟨_, hw, hRep⟩ := mem_filter.mp hz
    obtain ⟨i, a, hi⟩ := triple_with_repeat z.1 hRep
    let u := ((z.1 i, z.2 0), (z.2 1, z.2 2))
    have hSum : polynomialSum P z.1 = w (z.1 i) + 2 * w a := by
      conv_lhs => rw [← hi]
      fin_cases i <;> simp [polynomialSum, Fin.sum_univ_three, w] <;> ring
    have hu : u ∈ Q a := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hSum] at hw
      change w (z.1 i) - w (z.2 0) = w (z.2 1) + w (z.2 2) - 2 * w a
      simp only [polynomialSum, Fin.sum_univ_three] at hw
      change w (z.1 i) + 2 * w a = w (z.2 0) + w (z.2 1) + w (z.2 2) at hw
      omega
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨a, mem_univ _, mem_image.mpr ⟨u, hu, ?_⟩⟩⟩
    exact Prod.ext hi (by funext j; fin_cases j <;> rfl)
  refine (card_le_card hSub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : ↥A, pairWeightEnergy P A :=
      sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le.trans (hQ a))
    _ = _ := by simp [mul_assoc]

/-- Even inside the disjoint nonzero-defect part, all repeated coordinates
together cost at most a constant times the fourth moment times the support size. -/
theorem disjointTripleDefectCount_le_six_distinct_add (P : Polynomial ℤ)
    (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (disjointTripleDefectCount P A : ℝ) ≤
        ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
          polynomialSum P z.1 = polynomialSum P z.2 ∧ (∀ i j, z.1 i ≠ z.2 j) ∧
          linearSum z.1 ≠ linearSum z.2 ∧ Function.Injective z.1 ∧ Function.Injective z.2)).card : ℝ) +
        C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 := by
  classical
  obtain ⟨C, hC, hFour⟩ := pairWeightEnergy_le P hP η hη
  refine ⟨6 * C, by positivity, ?_⟩
  intro M hM A hA
  let Rows := (Fin 3 → ↥A) × (Fin 3 → ↥A)
  let E := (univ : Finset Rows).filter (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  let T := E.filter (fun z => (∀ i j, z.1 i ≠ z.2 j) ∧ linearSum z.1 ≠ linearSum z.2)
  let L := E.filter (fun z => ¬ Function.Injective z.1)
  let R := E.filter (fun z => ¬ Function.Injective z.2)
  have hL : L.card ≤ 3 * A.card * pairWeightEnergy P A := by
    simpa only [L, E, filter_filter] using repeated_left_triples_le P A
  have hR : R.card = L.card := by
    apply card_equiv (Equiv.prodComm _ _)
    intro z
    simp [R, L, E, eq_comm]
  let U := T.filter (fun z => Function.Injective z.1 ∧ Function.Injective z.2)
  have hSub : T ⊆ U ∪ (L ∪ R) := by
    intro z hz
    by_cases h₁ : Function.Injective z.1
    · by_cases h₂ : Function.Injective z.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hz, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hz).1, h₂⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hz).1, h₁⟩))
  have hNat : T.card ≤ U.card + 6 * A.card * pairWeightEnergy P A := by
    have h := (card_le_card hSub).trans (card_union_le _ _)
    have h' := card_union_le L R
    rw [hR] at h'
    rw [show 6 * A.card * pairWeightEnergy P A =
      3 * A.card * pairWeightEnergy P A + 3 * A.card * pairWeightEnergy P A by ring]
    omega
  have hTR : (T.card : ℝ) ≤ (U.card : ℝ) + 6 * (A.card : ℝ) * pairWeightEnergy P A := by
    exact_mod_cast hNat
  calc
    _ ≤ (U.card : ℝ) + 6 * (A.card : ℝ) * pairWeightEnergy P A := by
      simpa only [T, E, filter_filter, disjointTripleDefectCount] using hTR
    _ ≤ (U.card : ℝ) + 6 * (A.card : ℝ) * (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2) := by
      gcongr
      exact hFour M hM A hA
    _ = _ := by simp only [U, T, E, filter_filter, and_assoc]; ring

private theorem collision_partition_le {α : Type*} [DecidableEq α] (T : Finset α)
    (w : α → ℤ) (p : α → Prop) [DecidablePred p] :
    let G := T.filter p
    let O := T.filter (fun x => ¬ p x)
    ((T ×ˢ T).filter (fun z => w z.1 = w z.2)).card ≤
      2 * ((G ×ˢ G).filter (fun z => w z.1 = w z.2)).card +
      2 * ((O ×ˢ O).filter (fun z => w z.1 = w z.2)).card := by
  dsimp only
  let V := T.image w
  have hV (x) (hx : x ∈ T) : w x ∈ V := mem_image_of_mem _ hx
  rw [Taskdda5bdAux.pair_card T w V hV,
    Taskdda5bdAux.pair_card (T.filter p) w V (fun x hx => hV x (mem_filter.mp hx).1),
    Taskdda5bdAux.pair_card (T.filter (fun x => ¬ p x)) w V (fun x hx => hV x (mem_filter.mp hx).1),
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have he := card_filter_add_card_filter_not (s := T.filter (fun x => w x = t)) p
  rw [filter_comm (s := T) (p := fun x => w x = t) (q := p),
    filter_comm (s := T) (p := fun x => w x = t) (q := fun x => ¬ p x)] at he
  rw [← he]
  nlinarith only [two_mul_le_add_sq ((T.filter p).filter (fun x => w x = t)).card
    ((T.filter (fun x => ¬ p x)).filter (fun x => w x = t)).card]

/-- Adjoining arbitrary points costs a fourth moment times the square
of their number. Only rows containing an added point are marked. -/
theorem polynomialCollisionCount_three_extension (P : Polynomial ℤ) {A B : Finset ℕ}
    (hBA : B ⊆ A) :
    polynomialCollisionCount P A 3 ≤ 2 * polynomialCollisionCount P B 3 +
      18 * (A \ B).card ^ 2 * polynomialCollisionCount P A 2 := by
  classical
  let good (v : Fin 3 → ↥A) := ∀ i, (v i : ℕ) ∈ B
  let G := univ.filter good
  let O := univ.filter (fun v => ¬ good v)
  let out : Finset ↥A := univ.filter (fun a : ↥A => (a : ℕ) ∉ B)
  let w := polynomialSum P (A := A) (n := 3)
  have hG : ((G ×ˢ G).filter (fun z => w z.1 = w z.2)).card ≤ polynomialCollisionCount P B 3 := by
    let up (v : Fin 3 → ↥B) (i : Fin 3) : ↥A := ⟨v i, hBA (v i).property⟩
    apply card_le_card_of_surjOn (fun z : (Fin 3 → ↥B) × (Fin 3 → ↥B) => (up z.1, up z.2))
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp (mem_coe.mp hz)
    obtain ⟨h₁, h₂⟩ := mem_product.mp hz
    let down (v : Fin 3 → ↥A) (h : v ∈ G) (i : Fin 3) : ↥B := ⟨v i, (mem_filter.mp h).2 i⟩
    exact ⟨(down z.1 h₁, down z.2 h₂), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hw⟩), rfl⟩
  let K := (univ : Finset (Fin 3 × Fin 3)) ×ˢ (out ×ˢ out)
  let Q (p : ↥A × ↥A) := (univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2 + pairWeightDifference P p)
  have hQ (p) : (Q p).card ≤ polynomialCollisionCount P A 2 := by
    convert Conjectures.Goldbach.PatternAutocorrelation.shifted_le_diagonal
      (polynomialSum P (A := A) (n := 2)) (fun d => d + pairWeightDifference P p)
      (fun _ _ h => add_right_cancel h) using 1 <;>
        (apply congrArg card; ext z; simp [Q])
  let ins (p : (Fin 3 × Fin 3) × (↥A × ↥A)) (z : (Fin 2 → ↥A) × (Fin 2 → ↥A)) :
      (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (p.1.1.insertNth p.2.1 z.1, p.1.2.insertNth p.2.2 z.2)
  have hSub : (O ×ˢ O).filter (fun z => w z.1 = w z.2) ⊆ K.biUnion (fun p => (Q p.2).image (ins p)) := by
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    obtain ⟨i, hi⟩ := not_forall.mp (mem_filter.mp hx).2
    obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp hy).2
    let p := ((i, j), z.1 i, z.2 j)
    have hp : p ∈ K := mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
    refine mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨(i.removeNth z.1, j.removeNth z.2), ?_, ?_⟩⟩
    · dsimp only [w, polynomialSum] at hw
      rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j] at hw
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only [polynomialSum, pairWeightDifference, p, Fin.removeNth]
      linarith only [hw]
    · exact Prod.ext (Fin.insertNth_self_removeNth i z.1) (Fin.insertNth_self_removeNth j z.2)
  have hout : out.card ≤ (A \ B).card := by
    apply card_le_card_of_injOn (fun a : ↥A => (a : ℕ))
    · intro a ha
      exact mem_coe.mpr (mem_sdiff.mpr ⟨a.property, (mem_filter.mp (mem_coe.mp ha)).2⟩)
    · exact Subtype.coe_injective.injOn
  have hO : ((O ×ˢ O).filter (fun z => w z.1 = w z.2)).card ≤
      9 * (A \ B).card ^ 2 * polynomialCollisionCount P A 2 := by
    refine (card_le_card hSub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ K, polynomialCollisionCount P A 2 := sum_le_sum fun p _ => card_image_le.trans (hQ p.2)
      _ = 9 * out.card ^ 2 * polynomialCollisionCount P A 2 := by simp [K, card_product, sq, mul_assoc]
      _ ≤ _ := by gcongr
  have hSplit := collision_partition_le univ w good
  change _ ≤ 2 * ((G ×ˢ G).filter (fun z => w z.1 = w z.2)).card +
    2 * ((O ×ˢ O).filter (fun z => w z.1 = w z.2)).card at hSplit
  rw [univ_product_univ] at hSplit
  calc
    _ ≤ _ := hSplit
    _ ≤ 2 * polynomialCollisionCount P B 3 + 2 * (9 * (A \ B).card ^ 2 * polynomialCollisionCount P A 2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hO)
    _ = _ := by ring

/-- Uniformly over every sub-support B, the sixth moment is controlled by
its disjoint nonzero-defect triples and the number of points outside B. -/
theorem polynomialCollisionCount_three_extension_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ B ⊆ A,
      (polynomialCollisionCount P A 3 : ℝ) ≤ 2 * disjointTripleDefectCount P B +
        C * (M : ℝ) ^ η * ((B.card : ℝ) ^ 3 + ((A \ B).card : ℝ) ^ 2 * (A.card : ℝ) ^ 2) := by
  obtain ⟨D, hD, hSix⟩ := polynomialCollisionCount_three_le_disjoint_add P hP η hη
  obtain ⟨E, hE, hFour⟩ := pairWeightEnergy_le P hP.ge η hη
  let C := max (2 * D) (18 * E)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M hM A hA B hBA
  have h4 := (Nat.cast_le (α := ℝ)).mpr (polynomialCollisionCount_two_le_pairWeightEnergy P A)
  calc
    _ ≤ 2 * (polynomialCollisionCount P B 3 : ℝ) +
        18 * ((A \ B).card : ℝ) ^ 2 * polynomialCollisionCount P A 2 := by
      exact_mod_cast polynomialCollisionCount_three_extension P hBA
    _ ≤ 2 * (disjointTripleDefectCount P B + D * (M : ℝ) ^ η * (B.card : ℝ) ^ 3) +
        18 * ((A \ B).card : ℝ) ^ 2 * (E * (M : ℝ) ^ η * (A.card : ℝ) ^ 2) := by
      gcongr
      · exact hSix M hM B (hBA.trans hA)
      · exact h4.trans (hFour M hM A hA)
    _ = 2 * disjointTripleDefectCount P B +
        (2 * D * ((M : ℝ) ^ η * (B.card : ℝ) ^ 3) +
         18 * E * ((M : ℝ) ^ η * ((A \ B).card : ℝ) ^ 2 * (A.card : ℝ) ^ 2)) := by ring
    _ ≤ 2 * disjointTripleDefectCount P B + (C * ((M : ℝ) ^ η * (B.card : ℝ) ^ 3) +
         C * ((M : ℝ) ^ η * ((A \ B).card : ℝ) ^ 2 * (A.card : ℝ) ^ 2)) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

private theorem singleCancellation_sqrt_difference_aux (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (D : Finset ℤ),
        (∀ z : (Fin 3 → ↥A) × (Fin 3 → ↥A),
          polynomialSum P z.1 = polynomialSum P z.2 → (∀ i j, z.1 i ≠ z.2 j) →
          linearSum z.1 - linearSum z.2 ∈ D) →
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 3 * Real.sqrt (D.card *
            Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card) +
            (A.card : ℝ) ^ 4) := by
  obtain ⟨Cq, hCq, hQ⟩ := disjointPairFiber_uniform P hP η hη
  obtain ⟨Ce, hCe, hE⟩ := pairWeightEnergy_le P hP.ge η hη
  obtain ⟨Cf, hCf, hF⟩ := polynomialCollisionCount_three_le_sqrt_difference P hP.ge η hη
  let C := 9 * Real.sqrt (Cq * Cf) + 81 * Ce
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro M hM A hA S D hD
  let n : ℝ := A.card
  let m : ℝ := (M : ℝ) ^ η
  have hN : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have h4 : (polynomialCollisionCount P A 2 : ℝ) ≤ Ce * m * n ^ 2 :=
    (Nat.cast_le.mpr (polynomialCollisionCount_two_le_pairWeightEnergy P A)).trans (hE M hM A hA)
  let b := Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h6 : (polynomialCollisionCount P A 3 : ℝ) ≤ Cf * m * n ^ 3 * b := hF M hM A hA
  let R := Real.sqrt (Cq * Cf) * m * n ^ 2 * Real.sqrt (D.card * b)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRad : Real.sqrt (D.card * (Cq * m * n) * polynomialCollisionCount P A 3) ≤ R := by
    refine Real.sqrt_le_iff.mpr ⟨hR, ?_⟩
    calc
      _ ≤ (D.card : ℝ) * (Cq * m * n) * (Cf * m * n ^ 3 * b) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by
        dsimp only [R]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
  calc
    _ ≤ 9 * n * Real.sqrt (D.card * (Cq * m * n) * polynomialCollisionCount P A 3) +
        81 * n ^ 2 * polynomialCollisionCount P A 2 :=
      singleCancellation_root_le_of_triple_defect_support P S D (hQ M hM A hA) hD
    _ ≤ 9 * n * R + 81 * n ^ 2 * (Ce * m * n ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRad (by positivity))
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 9 * Real.sqrt (Cq * Cf) * (m * (n ^ 3 * Real.sqrt (D.card * b))) +
        81 * Ce * (m * n ^ 4) := by dsimp only [R]; ring
    _ ≤ C * (m * (n ^ 3 * Real.sqrt (D.card * b))) + C * (m * n ^ 4) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by change _ = C * m * (n ^ 3 * Real.sqrt (D.card * b) + n ^ 4); ring

private theorem singleCancellation_root_bound_aux (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) (D : Finset ℤ),
        (∀ z : (Fin 3 → ↥A) × (Fin 3 → ↥A),
          polynomialSum P z.1 = polynomialSum P z.2 → (∀ i j, z.1 i ≠ z.2 j) →
          linearSum z.1 - linearSum z.2 ∈ D) →
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 3 * Real.sqrt (D.card * (A.card : ℝ)) +
            (A.card : ℝ) ^ 4) := by
  obtain ⟨C, hC, hBound⟩ := singleCancellation_sqrt_difference_aux P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA S D hD
  refine (hBound M hM A hA S D hD).trans ?_
  have hΔ : (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card ≤ A.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, card_image_of_injective _ Nat.cast_injective, sq]
  have hs : Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card ≤ (A.card : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hΔ⟩
  gcongr

/-- The signed defects of all disjoint three-coordinate collisions. -/
def disjointTripleLinearDefects (P : Polynomial ℤ) (A : Finset ℕ) : Finset ℤ :=
  ((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2 ∧ ∀ i j, z.1 i ≠ z.2 j)).image
      (fun z => linearSum z.1 - linearSum z.2)

private theorem disjointTripleDefectCount_le_defects_mul (P : Polynomial ℤ) (A : Finset ℕ) :
    disjointTripleDefectCount P A ≤ ((disjointTripleLinearDefects P A).erase 0).card *
      tailCorrelation P A 0 := by
  classical
  let D := (disjointTripleLinearDefects P A).erase 0
  have hSel := Conjectures.Goldbach.TripleGapCounts.selected_gaps
    (polynomialSum P (A := A) (n := 3)) linearSum D
  refine (card_le_card ?_).trans (hSel.trans_eq ?_)
  · intro z hz
    obtain ⟨_, hw, hcross, hd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, hw, mem_erase.mpr ⟨sub_ne_zero.mpr hd,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hw, hcross⟩)⟩⟩
  · congr 1
    apply congrArg card
    ext z
    simp [tailLabel, Prod.ext_iff, and_comm]

/-- The loss above cubic order is at most the smaller of the square root
of the difference count and the number of realized nonzero triple defects. -/
theorem disjointTripleDefectCount_le_min (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (disjointTripleDefectCount P A : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 *
        min (Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card)
          (((disjointTripleLinearDefects P A).erase 0).card : ℝ) := by
  obtain ⟨B, hB, hSix⟩ := polynomialCollisionCount_three_le_sqrt_difference P hP.ge η hη
  obtain ⟨E, hE, hTail⟩ := tailCorrelation_le P hP η hη
  refine ⟨max B E, by positivity, ?_⟩
  intro M hM A hA
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hSub : disjointTripleDefectCount P A ≤ polynomialCollisionCount P A 3 := by
      exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩
    exact (Nat.cast_le.mpr hSub).trans ((hSix M hM A hA).trans (by gcongr; exact le_max_left _ _))
  · have hNat := disjointTripleDefectCount_le_defects_mul P A
    let d : ℝ := ((disjointTripleLinearDefects P A).erase 0).card
    calc
      _ ≤ d * tailCorrelation P A 0 := by dsimp only [d]; exact_mod_cast hNat
      _ ≤ d * (E * (M : ℝ) ^ η * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (hTail M hM A hA 0) (Nat.cast_nonneg _)
      _ = E * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 * d := mul_comm _ _
      _ ≤ _ := by dsimp only [d]; gcongr; exact le_max_right _ _

/-- The mixed norm depends on the actual disjoint triple defects and on the
square root of the support difference count through the interpolated sixth moment. -/
theorem singleCancellation_root_bound_by_differences (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))),
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 3 *
            Real.sqrt ((disjointTripleLinearDefects P A).card *
              Real.sqrt (supportDifferences (A.image (fun a : ℕ => (a : ℤ)))).card) +
            (A.card : ℝ) ^ 4) := by
  obtain ⟨C, hC, hBound⟩ := singleCancellation_sqrt_difference_aux P hP η hη
  refine ⟨C, hC, fun M hM A hA S => hBound M hM A hA S (disjointTripleLinearDefects P A) ?_⟩
  intro z hw hdisj
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hw, hdisj⟩)

theorem singleCancellation_root_bound_by_triple_defects (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))),
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          C * (M : ℝ) ^ η *
            ((A.card : ℝ) ^ 3 * Real.sqrt ((disjointTripleLinearDefects P A).card * (A.card : ℝ)) +
              (A.card : ℝ) ^ 4) := by
  obtain ⟨C, hC, hBound⟩ := singleCancellation_root_bound_aux P hP η hη
  refine ⟨C, hC, fun M hM A hA S => hBound M hM A hA S (disjointTripleLinearDefects P A) ?_⟩
  intro z hWeight hCross
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hWeight, hCross⟩)

/-- On separated two-scale cubic supports, single-cancellation layers
cost at most an arbitrarily small ambient power times the fourth power
of the undilated interval length. -/
theorem cube_two_scale_singleCancellation_root_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ (A J : Finset ℕ) (N H : ℕ), 2 ≤ N →
      J ⊆ Icc 1 N → 16 * N < H → A ⊆ J ∪ J.image (fun j => H * j) → A ⊆ Icc 1 M →
      ∀ (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))),
        let P : Polynomial ℤ := Polynomial.X ^ 3
        nonzeroDefectRootSum P S (singleCancellationCorrelation P A) ≤
          C * (M : ℝ) ^ η * (N : ℝ) ^ 4 := by
  let P : Polynomial ℤ := Polynomial.X ^ 3
  have hP : P.natDegree = 3 := by simp [P]
  obtain ⟨C, hC, hBound⟩ := singleCancellation_root_bound_aux P hP η hη
  refine ⟨80 * C, by positivity, ?_⟩
  intro M hM A J N H hN hJ hSep hA hAM S
  let D := twoScaleTripleDefects N H
  have hDC : (D.card : ℝ) ≤ 25 * (N : ℝ) := by
    let I := Icc (-6 * (N : ℤ)) (6 * (N : ℤ))
    have hI : I.card = 12 * N + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
    have hCard : D.card ≤ 25 * N := by
      change (I ∪ I.image (fun j => (H : ℤ) * j)).card ≤ _
      refine (card_union_le _ _).trans ?_
      have hIm : (I.image (fun j => (H : ℤ) * j)).card ≤ I.card := card_image_le
      omega
    exact_mod_cast hCard
  have hAC : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hJcard : J.card ≤ N := (card_le_card hJ).trans_eq (by simp)
    have hImage : (J.image (fun j => H * j)).card ≤ J.card := card_image_le
    exact_mod_cast (card_le_card hA).trans ((card_union_le _ _).trans
      (show J.card + (J.image (fun j => H * j)).card ≤ 2 * N by omega))
  have hSqrt : Real.sqrt (D.card * (A.card : ℝ)) ≤ 8 * (N : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ (25 * (N : ℝ)) * (2 * (N : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (N : ℝ)]
  calc
    _ ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 3 * Real.sqrt (D.card * (A.card : ℝ)) +
        (A.card : ℝ) ^ 4) := hBound M hM A hAM S D (cube_disjoint_triple_defect_mem hJ hSep hA)
    _ ≤ C * (M : ℝ) ^ η * ((2 * (N : ℝ)) ^ 3 * (8 * (N : ℝ)) + (2 * (N : ℝ)) ^ 4) := by gcongr
    _ = _ := by ring

/-- The modulus left after cancelling the derivative in the first-order
Taylor congruence on the progression with initial value r and step q. -/
noncomputable def progressionPeriod (P : Polynomial ℤ) (r q : ℕ) : ℕ :=
  q / Int.gcd q (P.derivative.eval (r : ℤ))

private def progressionDefects (q m R : ℕ) : Finset ℤ :=
  ((Icc (-(R : ℤ)) R).erase 0).image (fun j => (q : ℤ) * m * j)

private theorem progressionDefects_card_le (q m R : ℕ) :
    (progressionDefects q m R).card ≤ 2 * R := by
  refine card_image_le.trans ?_
  have hz : (0 : ℤ) ∈ Icc (-(R : ℤ)) R := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [card_erase_of_mem hz, Int.card_Icc]
  omega

private theorem progression_row (P : Polynomial ℤ) {A : Finset ℕ} {r q L k : ℕ}
    (hA : A ⊆ (range (L + 1)).image (fun j => r + q * j)) (v : Fin k → ↥A) :
    ∃ t u : ℤ, 0 ≤ t ∧ t ≤ (k : ℤ) * L ∧
      linearSum v = k * (r : ℤ) + q * t ∧
      polynomialSum P v = k * P.eval (r : ℤ) + q * P.derivative.eval (r : ℤ) * t + q ^ 2 * u := by
  have ht (i : Fin k) := mem_image.mp (hA (v i).property)
  choose j hj he using ht
  let x (i : Fin k) : ℤ := j i
  have hEntry (i : Fin k) : ((v i : ℕ) : ℤ) = r + q * x i := by
    dsimp only [x]
    exact_mod_cast (he i).symm
  have hTaylor (i : Fin k) : ∃ u : ℤ, P.eval ((v i : ℕ) : ℤ) =
      P.eval (r : ℤ) + q * P.derivative.eval (r : ℤ) * x i + q ^ 2 * u := by
    obtain ⟨a, ha⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add (r : ℤ) ((q : ℤ) * x i)
    refine ⟨a * x i ^ 2, ?_⟩
    rw [hEntry, ← ha]
    ring
  choose u hu using hTaylor
  refine ⟨∑ i, x i, ∑ i, u i, sum_nonneg (fun i _ => Int.natCast_nonneg _), ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : Fin k, (L : ℤ) := sum_le_sum fun i _ => by
        dsimp only [x]
        exact_mod_cast (show j i ≤ L from Nat.le_of_lt_succ (mem_range.mp (hj i)))
      _ = _ := by simp
  · simp only [linearSum, hEntry, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · simp only [polynomialSum, hu, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- On a progression every nonzero defect of a polynomial collision has
the form q m j with 0 < |j| ≤ k L / m and m = q / gcd(q,P'(r)). -/
private theorem progression_defect_mem (P : Polynomial ℤ) {A : Finset ℕ} {r q L k : ℕ}
    (hq : 0 < q) (hA : A ⊆ (range (L + 1)).image (fun j => r + q * j))
    {v w : Fin k → ↥A} (hw : polynomialSum P v = polynomialSum P w)
    (hd : linearSum v ≠ linearSum w) :
    linearSum v - linearSum w ∈ progressionDefects q (progressionPeriod P r q)
      (k * L / progressionPeriod P r q) := by
  let m := progressionPeriod P r q
  let c := P.derivative.eval (r : ℤ)
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hm : 0 < m := Int.natAbs_div_gcd_pos_of_ne_zero_left c hq'.ne'
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨t, a, ht₀, ht, hv, hp⟩ := progression_row P hA v
  obtain ⟨s, b, hs₀, hs, hv', hp'⟩ := progression_row P hA w
  have hMul : (q : ℤ) * (c * t - c * s) = q * (q * (b - a)) := by
    dsimp [c]
    linarith only [hp, hp', hw]
  have hMod : c * s ≡ c * t [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨b - a, mul_left_cancel₀ hq'.ne' hMul⟩
  have hDiv : (m : ℤ) ∣ t - s := Int.modEq_iff_dvd.mp (hMod.cancel_left_div_gcd hq')
  obtain ⟨j, hj⟩ := hDiv
  have hDiff : linearSum v - linearSum w = (q : ℤ) * m * j := by
    rw [hv, hv']
    linear_combination (q : ℤ) * hj
  have hIdx : |j| * m ≤ (k : ℤ) * L := by
    have hts : |t - s| ≤ (k : ℤ) * L := abs_le.mpr ⟨by omega, by omega⟩
    rwa [hj, abs_mul, abs_of_nonneg hm'.le, mul_comm] at hts
  have hBound : |j| ≤ ((k * L / m : ℕ) : ℤ) := by
    rw [Int.natCast_ediv, Int.natCast_mul]
    exact (Int.le_ediv_iff_mul_le hm').mpr hIdx
  refine mem_image.mpr ⟨j, mem_erase.mpr ⟨?_, mem_Icc.mpr (abs_le.mp hBound)⟩, hDiff.symm⟩
  rintro rfl
  exact hd (sub_eq_zero.mp (by simpa only [mul_zero] using hDiff))

/-- For an arbitrary subset of a progression, the number of nonzero
three-coordinate defect layers costs only twice the index radius. -/
theorem disjointTripleDefectCount_progression (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ r q L : ℕ, 0 < q →
      A ⊆ (range (L + 1)).image (fun j => r + q * j) →
      (disjointTripleDefectCount P A : ℝ) ≤
        (2 * (3 * L / progressionPeriod P r q) : ℕ) * (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3) := by
  classical
  obtain ⟨C, hC, hCorr⟩ := tailCorrelation_le P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA r q L hq hProg
  let m := progressionPeriod P r q
  have hSub : (disjointTripleLinearDefects P A).erase 0 ⊆ progressionDefects q m (3 * L / m) := by
    intro d hd
    obtain ⟨hd₀, hd⟩ := mem_erase.mp hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    exact progression_defect_mem P hq hProg (mem_filter.mp hz).2.1 (sub_ne_zero.mp hd₀)
  have hD := (card_le_card hSub).trans (progressionDefects_card_le q m (3 * L / m))
  have hCount := disjointTripleDefectCount_le_defects_mul P A
  calc
    _ ≤ (((disjointTripleLinearDefects P A).erase 0).card : ℝ) * tailCorrelation P A 0 := by
      exact_mod_cast hCount
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hD) (hCorr M hM A hA 0) (Nat.cast_nonneg _) (by positivity)

private theorem singleton_cover_bound_by_count (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ∀ S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)),
      ∃ F : Finset (Finset ℤ),
        (∀ z ∈ S, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P S F ≤ (defects S).card * (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4) := by
  obtain ⟨C, hC, hCorr⟩ := tailCorrelation_le P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA S
  obtain ⟨F, hCover, hEq⟩ := singleton_defect_cover P S
  refine ⟨F, hCover, ?_⟩
  rw [hEq]
  let B := C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hLayer (d : ℤ) :
      Real.sqrt (∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) ^ 2) ≤ A.card * B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ ∈ defectShifts P S d, B ^ 2 :=
        sum_le_sum fun s _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hCorr M hM A hA s) _
      _ = ((defectShifts P S d).card : ℝ) * B ^ 2 := by simp
      _ ≤ (A.card : ℝ) ^ 2 * B ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast defectShifts_card_le P S d
      _ = _ := (mul_pow _ _ _).symm
  calc
    _ ≤ ∑ _ ∈ defects S, (A.card : ℝ) * B := sum_le_sum fun d _ => hLayer d
    _ = ((defects S).card : ℝ) * ((A.card : ℝ) * B) := by simp
    _ = _ := by dsimp only [B]; ring

/-- A cover by single defects, with its entire tail correlation (including
zero polynomial shifts), on an arbitrary subset of an arithmetic progression. -/
theorem progression_frozen_defect_budget (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ r q L : ℕ, 0 < q →
      A ⊆ (range (L + 1)).image (fun j => r + q * j) →
      ∃ F : Finset (Finset ℤ),
        (∀ z ∈ frozenCollisions P A, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P (frozenCollisions P A) F ≤
          (2 * (4 * L / progressionPeriod P r q) : ℕ) *
            (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4) := by
  classical
  obtain ⟨C, hC, hBound⟩ := singleton_cover_bound_by_count P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA r q L hq hProg
  let S := frozenCollisions P A
  let m := progressionPeriod P r q
  have hD : (defects S).card ≤ 2 * (4 * L / m) := by
    refine (card_le_card ?_).trans (progressionDefects_card_le q m (4 * L / m))
    intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    have hf := (mem_filter.mp hz).2
    apply progression_defect_mem P hq hProg hf.1
    intro he
    apply hf.2.2.2.2
    change (∑ i, (z.1 i : ℕ)) = ∑ i, (z.2 i : ℕ)
    unfold linearSum at he
    exact_mod_cast he
  obtain ⟨F, hCover, hRoot⟩ := hBound M hM A hA S
  exact ⟨F, hCover, hRoot.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (by positivity))⟩

/-- The required middle-support estimate holds throughout the progression
regime in which the Taylor congruence leaves at most a small power of M layers. -/
theorem middle_defect_budget_on_progressions (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ r q L : ℕ, 0 < q →
      A ⊆ (range (L + 1)).image (fun j => r + q * j) →
      ((2 * (4 * L / progressionPeriod P r q) : ℕ) : ℝ) ≤ (M : ℝ) ^ (ε / 4) →
      ∃ F : Finset (Finset ℤ),
        (∀ z ∈ frozenCollisions P A, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P (frozenCollisions P A) F ≤
          B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 := by
  obtain ⟨B, hB, hBudget⟩ := progression_frozen_defect_budget P hP (ε / 4) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro M hM A hA r q L hq hProg hRadius
  obtain ⟨F, hCover, hRoot⟩ := hBudget M hM A hA r q L hq hProg
  refine ⟨F, hCover, hRoot.trans ?_⟩
  calc
    _ ≤ (M : ℝ) ^ (ε / 4) * (B * (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hRadius (by positivity)
    _ = B * ((M : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4)) * (A.card : ℝ) ^ 4 := by ring
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast (show 0 < M by omega)), show ε / 4 + ε / 4 = ε / 2 by ring]

/-- At step 3L+1 on the residue class of 1, each cubic triple collision
has zero linear defect. The four-coordinate budget has at most two signed layers. -/
theorem cube_progression_triples_and_budget (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ L : ℕ,
      A ⊆ (range (L + 1)).image (fun j => 1 + (3 * L + 1) * j) →
      let P : Polynomial ℤ := Polynomial.X ^ 3
      disjointTripleDefectCount P A = 0 ∧
        ∃ F : Finset (Finset ℤ),
          (∀ z ∈ frozenCollisions P A, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
          defectLayerRootSum P (frozenCollisions P A) F ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
  let P : Polynomial ℤ := Polynomial.X ^ 3
  have hP : P.natDegree = 3 := by simp [P]
  obtain ⟨B, hB, hFour⟩ := progression_frozen_defect_budget P hP η hη
  obtain ⟨E, _, hThree⟩ := disjointTripleDefectCount_progression P hP η hη
  refine ⟨2 * B, by positivity, ?_⟩
  intro M hM A hA L hProg
  let q := 3 * L + 1
  have hq : 0 < q := Nat.succ_pos _
  have hm : progressionPeriod P 1 q = q := by
    have hc : P.derivative.eval (1 : ℤ) = 3 := by simp [P]
    unfold progressionPeriod
    rw [Nat.cast_one, hc]
    change q / Nat.gcd (3 * L + 1) 3 = q
    simp
  have h₃ := hThree M hM A hA 1 q L hq hProg
  rw [hm, Nat.div_eq_of_lt (show 3 * L < q by dsimp [q]; omega)] at h₃
  simp only [mul_zero, Nat.cast_zero, zero_mul] at h₃
  have hZero : disjointTripleDefectCount P A ≤ 0 := by exact_mod_cast h₃
  refine ⟨Nat.eq_zero_of_le_zero hZero, ?_⟩
  obtain ⟨F, hCover, hRoot⟩ := hFour M hM A hA 1 q L hq hProg
  have hRadius : 4 * L / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by dsimp [q]; omega)
  rw [hm] at hRoot
  refine ⟨F, hCover, hRoot.trans ?_⟩
  calc
    _ ≤ (2 : ℝ) * (B * (M : ℝ) ^ η * (A.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * (4 * L / q) ≤ 2 by omega)) (by positivity)
    _ = _ := by ring

/-- When the progression period exceeds 3L, adjoining up to a square
root of the final support size preserves cubic order for the full sixth moment. -/
theorem polynomialCollisionCount_three_progression_with_outliers (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ r q L : ℕ, 0 < q →
      3 * L < progressionPeriod P r q →
      (A \ (range (L + 1)).image (fun j => r + q * j)).card ^ 2 ≤ A.card →
      (polynomialCollisionCount P A 3 : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 := by
  obtain ⟨B, hB, hExt⟩ := polynomialCollisionCount_three_extension_bound P hP η hη
  obtain ⟨E, _, hCore⟩ := disjointTripleDefectCount_progression P hP η hη
  refine ⟨2 * B, by positivity, ?_⟩
  intro M hM A hA r q L hq hm hs
  let U := (range (L + 1)).image (fun j => r + q * j)
  let T := A ∩ U
  have hTA : T ⊆ A := inter_subset_left
  have hTU : T ⊆ U := inter_subset_right
  have hOut : A \ T = A \ U := by ext a; simp [T]
  have hT := hCore M hM T (hTA.trans hA) r q L hq hTU
  rw [Nat.div_eq_of_lt hm] at hT
  simp only [mul_zero, Nat.cast_zero, zero_mul] at hT
  have hz : (disjointTripleDefectCount P T : ℝ) = 0 := le_antisymm hT (Nat.cast_nonneg _)
  have h := hExt M hM A hA T hTA
  rw [hz, mul_zero, zero_add, hOut] at h
  have hs' : ((A \ U).card : ℝ) ^ 2 ≤ A.card := by exact_mod_cast hs
  have ht' : (T.card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card hTA)
  refine h.trans ?_
  calc
    _ ≤ B * (M : ℝ) ^ η * ((A.card : ℝ) ^ 3 + (A.card : ℝ) * (A.card : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-- For a fixed assignment of the exceptional coordinates, the difference
of two defects is an eight-coordinate defect on the progression itself. -/
private theorem frozen_defects_with_outliers (P : Polynomial ℤ) (A : Finset ℕ) (r q L : ℕ)
    (hq : 0 < q) :
    let U := (range (L + 1)).image (fun j => r + q * j)
    (defects (frozenCollisions P A)).card ≤ ((A \ U).card + 1) ^ 8 *
      (2 * (8 * L / progressionPeriod P r q) + 1) := by
  classical
  let U := (range (L + 1)).image (fun j => r + q * j)
  let S := frozenCollisions P A
  have hr : r ∈ U := mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
  let core (a : ↥A) : ↥U := if h : (a : ℕ) ∈ U then ⟨a, h⟩ else ⟨r, hr⟩
  let tag (a : ↥A) : Option ↥(A \ U) :=
    if h : (a : ℕ) ∈ U then none else some ⟨a, mem_sdiff.mpr ⟨a.property, h⟩⟩
  let sig (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) := (tag ∘ z.1, tag ∘ z.2)
  let d (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) := linearSum z.1 - linearSum z.2
  let m := progressionPeriod P r q
  let R := 8 * L / m
  let V := insert (0 : ℤ) (progressionDefects q m R)
  have hV : V.card ≤ 2 * R + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (progressionDefects_card_le _ _ _) _)
  have hEntry (f : ℕ → ℤ) {a b : ↥A} (he : tag a = tag b) :
      f (core a) - f (core b) = f a - f b := by
    by_cases ha : (a : ℕ) ∈ U <;> by_cases hb : (b : ℕ) ∈ U <;> simp [tag, ha, hb] at he
    · simp [core, ha, hb]
    · simp [core, hb, he]
  have hRow (f : ℕ → ℤ) {v w : Fin 4 → ↥A} (he : tag ∘ v = tag ∘ w) :
      (∑ i, f (core (v i))) - (∑ i, f (core (w i))) = (∑ i, f (v i)) - ∑ i, f (w i) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => hEntry f (congrFun he i))
  have hDiff {z w} (hz : z ∈ S) (hw : w ∈ S) (he : sig z = sig w) : d z - d w ∈ V := by
    let v := Fin.append (core ∘ z.1) (core ∘ w.2)
    let u := Fin.append (core ∘ w.1) (core ∘ z.2)
    have hLift (f : ℕ → ℤ) :
        (∑ i, f (v i)) - (∑ i, f (u i)) =
        ((∑ i, f (z.1 i)) - ∑ i, f (z.2 i)) - ((∑ i, f (w.1 i)) - ∑ i, f (w.2 i)) := by
      simp only [v, u, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]
      linarith only [hRow f (congrArg Prod.fst he), hRow f (congrArg Prod.snd he)]
    have hLin : linearSum v - linearSum u = d z - d w := hLift (fun a => (a : ℤ))
    by_cases hd : d z - d w = 0
    · exact hd ▸ mem_insert_self _ _
    have hWeight : polynomialSum P v = polynomialSum P u := by
      have h := hLift (fun a => P.eval (a : ℤ))
      change polynomialSum P v - polynomialSum P u =
        (polynomialSum P z.1 - polynomialSum P z.2) - (polynomialSum P w.1 - polynomialSum P w.2) at h
      rw [(mem_filter.mp hz).2.1, (mem_filter.mp hw).2.1, sub_self, sub_self] at h
      omega
    exact mem_insert_of_mem (hLin ▸ progression_defect_mem P hq (Subset.rfl : U ⊆ U) hWeight
      (sub_ne_zero.mp (hLin ▸ hd)))
  let F (t : (Fin 4 → Option ↥(A \ U)) × (Fin 4 → Option ↥(A \ U))) := S.filter (fun z => sig z = t)
  have hFiber (t) : (defects (F t)).card ≤ 2 * R + 1 := by
    by_cases hn : (F t).Nonempty
    · obtain ⟨w, hw⟩ := hn
      refine (card_le_card_of_injOn (fun j : ℤ => j - d w) ?_ (sub_left_injective.injOn)).trans hV
      intro j hj
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hj)
      exact hDiff (mem_filter.mp hz).1 (mem_filter.mp hw).1 ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    · simp [not_nonempty_iff_eq_empty.mp hn, defects]
  have hSub : defects S ⊆ univ.biUnion (fun t => defects (F t)) := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨sig z, mem_univ _, mem_image_of_mem _ (mem_filter.mpr ⟨hz, rfl⟩)⟩
  refine (card_le_card hSub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : (Fin 4 → Option ↥(A \ U)) × (Fin 4 → Option ↥(A \ U)), (2 * R + 1) :=
      sum_le_sum (fun t _ => hFiber t)
    _ = _ := by simp [Fintype.card_prod, ← pow_add, U, R, m]

/-- The full cover budget survives arbitrary exceptions at a cost given by
their eight possible coordinate positions and the progression index radius. -/
theorem progression_frozen_budget_with_outliers (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ r q L : ℕ, 0 < q →
      let U := (range (L + 1)).image (fun j => r + q * j)
      ∃ F : Finset (Finset ℤ),
        (∀ z ∈ frozenCollisions P A, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P (frozenCollisions P A) F ≤
          (((A \ U).card + 1) ^ 8 * (2 * (8 * L / progressionPeriod P r q) + 1) : ℕ) *
            (C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4) := by
  obtain ⟨C, hC, hBound⟩ := singleton_cover_bound_by_count P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA r q L hq
  obtain ⟨F, hCover, hRoot⟩ := hBound M hM A hA (frozenCollisions P A)
  exact ⟨F, hCover, hRoot.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (frozen_defects_with_outliers P A r q L hq)) (by positivity))⟩

/-- Completing a tail at one chosen first pair per shift bounds the full
singleton cover by the number of polynomial collisions at the selected defects. -/
theorem singleton_cover_le_completions (P : Polynomial ℤ) {A : Finset ℕ}
    (S : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))) :
    ∃ F : Finset (Finset ℤ),
      (∀ z ∈ S, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
      defectLayerRootSum P S F ≤
        ((((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
          (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
          (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)).card : ℝ) := by
  classical
  obtain ⟨F, hCover, hRoot⟩ := singleton_defect_cover P S
  refine ⟨F, hCover, hRoot.le.trans ?_⟩
  let T (s : ℤ × ℤ) := (univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
    (fun z => tailLabel P z.1 = tailLabel P z.2 + s)
  let U := (defects S).sigma (fun d => (defectShifts P S d).sigma T)
  let V := ((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)).filter
    (fun z => linearSum z.1 - linearSum z.2 ∈ defects S)
  have hCount : U.card ≤ V.card := by
    apply card_le_card_of_surjOn (fun z =>
      ⟨(firstPairAndDefect z).2, tailShift P (firstPairAndDefect z), tailPair z⟩)
    rintro ⟨d, s, v, w⟩ hx
    obtain ⟨hd, hs⟩ := mem_sigma.mp (mem_coe.mp hx)
    obtain ⟨hs, ht⟩ := mem_sigma.mp hs
    obtain ⟨p, hp⟩ := defectShift_anchor P hs
    have ht' := (mem_filter.mp ht).2
    let z : (Fin 4 → ↥A) × (Fin 4 → ↥A) := (Fin.cons p.1 v, Fin.cons p.2 w)
    have hl := congrArg Prod.fst ht'
    have hw := congrArg Prod.snd ht'
    have ha := congrArg Prod.fst hp
    have hb := congrArg Prod.snd hp
    dsimp only [tailLabel, Prod.fst_add, Prod.snd_add] at hl hw
    dsimp only [tailShift, pairWeightDifference] at ha hb
    have hD : linearSum z.1 - linearSum z.2 = d := by
      simp only [z, linearSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [linearSum, Fin.sum_univ_succ] at hl
      linarith only [hl, ha]
    have hP : polynomialSum P z.1 = polynomialSum P z.2 := by
      simp only [z, polynomialSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [polynomialSum, Fin.sum_univ_succ] at hw
      linarith only [hw, hb]
    refine ⟨z, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hP⟩, hD ▸ hd⟩), ?_⟩
    change (⟨linearSum z.1 - linearSum z.2,
      tailShift P ((z.1 0, z.2 0), linearSum z.1 - linearSum z.2), tailPair z⟩ :
        Σ _ : ℤ, Σ _ : ℤ × ℤ, (Fin 3 → ↥A) × (Fin 3 → ↥A)) = _
    rw [hD]
    change (⟨d, tailShift P (p, d), (v, w)⟩ :
      Σ _ : ℤ, Σ _ : ℤ × ℤ, (Fin 3 → ↥A) × (Fin 3 → ↥A)) = _
    rw [hp]
  calc
    _ ≤ ∑ d ∈ defects S, ∑ s ∈ defectShifts P S d, (tailCorrelation P A s : ℝ) := by
      apply sum_le_sum
      intro d _
      exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _),
        sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)⟩
    _ = (U.card : ℝ) := by simp [U, T, card_sigma, tailCorrelation]
    _ ≤ _ := Nat.cast_le.mpr hCount

/-- Mixed frozen witnesses on two separated cubic scales satisfy the cover
estimate with the full tail correlation, including every cancellation. -/
theorem cube_mixed_witness_cover_budget (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A J : Finset ℕ) (N H : ℕ), 2 ≤ N → J ⊆ Icc 1 N →
      16 * N < H → A ⊆ J ∪ J.image (fun j => H * j) →
      let P : Polynomial ℤ := Polynomial.X ^ 3
      let S := (frozenCollisions P A).filter fun z =>
        (cubeScaleMask N (signedRows z)).Nonempty ∧
          (cubeScaleMask N (signedRows z))ᶜ.Nonempty
      ∃ F : Finset (Finset ℤ),
        (∀ z ∈ S, ∃ I ∈ F, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P S F ≤ C * (N : ℝ) ^ η * (N : ℝ) ^ 4 := by
  obtain ⟨B, hB, hQuad⟩ := signedCubeQuadruples_card_le (η / 2) (by positivity)
  refine ⟨256 * B ^ 2, by positivity, ?_⟩
  intro A J N H hN hJ hSep hA P S
  obtain ⟨F, hCover, hRoot⟩ := singleton_cover_le_completions P S
  refine ⟨F, hCover, hRoot.trans ?_⟩
  calc
    _ ≤ 256 * ((signedCubeQuadruples N).card : ℝ) ^ 2 := by
      exact_mod_cast cube_mixed_completion_count_le hJ hSep hA
    _ ≤ 256 * (B * (N : ℝ) ^ (η / 2) * (N : ℝ) ^ 2) ^ 2 := by gcongr; exact hQuad N hN
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ N)]
      norm_num [show (η / 2) * 2 = η by ring]
      ring

private def taxicabDigits (p q : ℕ) : Fin 4 → ℕ × ℕ :=
  ![(p, 0), (q, 0), (0, p), (0, q)]

private def scaleDigits (a b : ℕ) (x : ℕ × ℕ) := a * x.1 + b * x.2

private theorem scaleDigits_inj {a b : ℕ} (ha : 0 < a) {x y : ℕ × ℕ}
    (hx : a * x.1 < b) (hy : a * y.1 < b) (he : scaleDigits a b x = scaleDigits a b y) :
    x = y := by
  change a * x.1 + b * x.2 = a * y.1 + b * y.2 at he
  have h := congrArg (fun n => n / b) he
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hy, Nat.zero_add] at h
  apply Prod.ext _ h
  rw [h] at he
  exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel he)

private theorem taxicab_defect_mem {A : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hab : 24 * a < b)
    (hA : ∀ i, scaleDigits a b (taxicabDigits 1 12 i) ∈ A ∧
      scaleDigits a b (taxicabDigits 9 10 i) ∈ A) :
    -6 * ((a : ℤ) + b) ∈ defects (frozenCollisions (Polynomial.X ^ 3) A) := by
  let X := taxicabDigits 1 12
  let Y := taxicabDigits 9 10
  let f := scaleDigits a b
  let z : (Fin 4 → ↥A) × (Fin 4 → ↥A) :=
    (fun i => ⟨f (X i), (hA i).1⟩, fun i => ⟨f (Y i), (hA i).2⟩)
  let E := (univ.image X) ∪ (univ.image Y)
  have hsmall : ∀ x ∈ E, x.1 ≤ 12 := by decide
  have hAxis : ∀ x ∈ E, x.1 = 0 ∨ x.2 = 0 := by decide
  have hf : Set.InjOn f (E : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact scaleDigits_inj ha
      ((Nat.mul_le_mul_left a (hsmall x hx)).trans_lt (by omega))
      ((Nat.mul_le_mul_left a (hsmall y hy)).trans_lt (by omega)) he
  have hX (i) : X i ∈ E := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hY (i) : Y i ∈ E := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hCard : ((univ.image (f ∘ X)) ∪ (univ.image (f ∘ Y))).card = 8 := by
    rw [← image_image, ← image_image, ← image_union, card_image_of_injOn hf]
    decide
  let sqr (x : ℕ × ℕ) : ℕ × ℕ := (x.1 ^ 2, x.2 ^ 2)
  have hSquare (x) (hx : x ∈ E) : (f x) ^ 2 = scaleDigits (a ^ 2) (b ^ 2) (sqr x) := by
    rcases hAxis x hx with h | h <;> simp [f, scaleDigits, sqr, h, mul_pow]
  have hAdd (u v : ℕ) (x y : ℕ × ℕ) :
      scaleDigits u v x + scaleDigits u v y = scaleDigits u v (x + y) := by
    simp [scaleDigits, mul_add]
    omega
  have hPairs : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      X i + X j ≠ Y k + Y l ∧ sqr (X i) + sqr (X j) ≠ sqr (Y k) + sqr (Y l) := by decide
  have hPair {x y u v : ℕ × ℕ} (hx : x ∈ E) (hy : y ∈ E) (hu : u ∈ E) (hv : v ∈ E)
      (h : x + y ≠ u + v ∧ sqr x + sqr y ≠ sqr u + sqr v) :
      f x + f y ≠ f u + f v ∧ (f x) ^ 2 + (f y) ^ 2 ≠ (f u) ^ 2 + (f v) ^ 2 := by
    have hLin (s t : ℕ × ℕ) (hs : s ∈ E) (ht : t ∈ E) : a * (s + t).1 < b := by
      apply lt_of_le_of_lt _ hab
      rw [mul_comm 24 a]
      exact Nat.mul_le_mul_left a (by change s.1 + t.1 ≤ 24; have := hsmall s hs; have := hsmall t ht; omega)
    have hSq (s t : ℕ × ℕ) (hs : s ∈ E) (ht : t ∈ E) :
        a ^ 2 * (sqr s + sqr t).1 < b ^ 2 := by
      have hs' := Nat.pow_le_pow_left (hsmall s hs) 2
      have ht' := Nat.pow_le_pow_left (hsmall t ht) 2
      calc
        _ ≤ a ^ 2 * (24 ^ 2) := Nat.mul_le_mul_left _ (by change s.1 ^ 2 + t.1 ^ 2 ≤ 24 ^ 2; omega)
        _ = (24 * a) ^ 2 := by ring
        _ < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
    constructor
    · change scaleDigits a b x + _ ≠ _
      rw [show f = scaleDigits a b from rfl, hAdd, hAdd]
      exact fun he => h.1 (scaleDigits_inj ha (hLin _ _ hx hy) (hLin _ _ hu hv) he)
    · rw [hSquare x hx, hSquare y hy, hSquare u hu, hSquare v hv, hAdd, hAdd]
      exact fun he => h.2 (scaleDigits_inj (Nat.pow_pos ha) (hSq _ _ hx hy) (hSq _ _ hu hv) he)
  have hWeight : polynomialSum (Polynomial.X ^ 3) z.1 = polynomialSum (Polynomial.X ^ 3) z.2 := by
    simp [polynomialSum, z, f, X, Y, taxicabDigits, scaleDigits, Fin.sum_univ_four]
    ring
  have hLin : linearSum z.1 - linearSum z.2 = -6 * ((a : ℤ) + b) := by
    simp [linearSum, z, f, X, Y, taxicabDigits, scaleDigits, Fin.sum_univ_four]
    ring
  refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hWeight, ?_, ?_, hCard, ?_⟩, hLin⟩
  · intro ij he
    have hDisj : ∀ i j, X i ≠ Y j := by decide
    exact hDisj _ _ (hf (hX _) (hY _) he)
  · intro ij kl hij hkl
    exact hPair (hX _) (hX _) (hY _) (hY _) ((hPairs _ _ _ _ hij hkl))
  · intro he
    change (∑ i, (z.1 i : ℕ)) = ∑ i, (z.2 i : ℕ) at he
    have he' : linearSum z.1 = linearSum z.2 := by unfold linearSum; exact_mod_cast he
    rw [he', sub_self] at hLin
    omega

/-- Two copies of the sum-of-two-cubes identity for 1729, dilated
independently, give distinct frozen defects throughout a square of parameters. -/
theorem cube_two_scale_many_frozen_defects (N H : ℕ) (hH : 24 * N < H) :
    let J := Icc 1 (12 * N)
    let A := J ∪ J.image (fun i => H * i)
    N ^ 2 ≤ (defects (frozenCollisions (Polynomial.X ^ 3) A)).card ∧
      N ^ 2 ≤ (supportDifferences (A.image (fun i : ℕ => (i : ℤ)))).card := by
  let J := Icc 1 (12 * N)
  let A := J ∪ J.image (fun i => H * i)
  let I := Icc 1 N
  let G := I ×ˢ I
  have hCard : G.card = N ^ 2 := by simp [G, I, sq]
  have hLow {x : ℕ} (hx : x ∈ I) : x ∈ J := mem_Icc.mpr ⟨(mem_Icc.mp hx).1, by
    have := (mem_Icc.mp hx).2; omega⟩
  have hSmall {x : ℕ} (hx : x ∈ I) : 1 * x < H := by have := (mem_Icc.mp hx).2; omega
  have hScaled {u x : ℕ} (hu : 1 ≤ u ∧ u ≤ 12) (hx : x ∈ I) : u * x ∈ J := by
    obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨Nat.mul_pos hu.1 hx₁, Nat.mul_le_mul hu.2 hx₂⟩
  rw [← hCard]
  constructor
  · apply card_le_card_of_injOn (fun p : ℕ × ℕ => -6 * ((p.1 : ℤ) + H * p.2))
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_coe.mp hp)
      have hy₁ := (mem_Icc.mp hy).1
      have hgap : 24 * p.1 < H * p.2 :=
        ((Nat.mul_le_mul_left 24 (mem_Icc.mp hx).2).trans_lt hH).trans_le
          (Nat.le_mul_of_pos_right _ hy₁)
      have hMem (u : ℕ) (hu : 1 ≤ u ∧ u ≤ 12) :
          u * p.1 ∈ A ∧ u * (H * p.2) ∈ A := by
        refine ⟨mem_union_left _ (hScaled hu hx), mem_union_right _ ?_⟩
        exact mem_image.mpr ⟨u * p.2, hScaled hu hy, by ring⟩
      have hT (u v : ℕ) (hu : 1 ≤ u ∧ u ≤ 12) (hv : 1 ≤ v ∧ v ≤ 12) (i : Fin 4) :
          scaleDigits p.1 (H * p.2) (taxicabDigits u v i) ∈ A := by
        fin_cases i <;> simp [taxicabDigits, scaleDigits, mul_comm p.1, mul_comm (H * p.2),
          (hMem u hu).1, (hMem u hu).2, (hMem v hv).1, (hMem v hv).2]
      have hd := taxicab_defect_mem (mem_Icc.mp hx).1 hgap (fun i =>
        ⟨hT 1 12 (by decide) (by decide) i, hT 9 10 (by decide) (by decide) i⟩)
      exact mem_coe.mpr (by simpa only [Nat.cast_mul] using hd)
    · intro p hp q hq he
      obtain ⟨hp₁, _⟩ := mem_product.mp (mem_coe.mp hp)
      obtain ⟨hq₁, _⟩ := mem_product.mp (mem_coe.mp hq)
      apply scaleDigits_inj (a := 1) (by decide) (hSmall hp₁) (hSmall hq₁)
      simp only [scaleDigits, one_mul]
      dsimp at he
      exact_mod_cast (show (p.1 : ℤ) + H * p.2 = q.1 + H * q.2 by omega)
  · apply card_le_card_of_injOn (fun p : ℕ × ℕ => (H : ℤ) * p.2 - p.1)
    · intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_coe.mp hp)
      have hxA : p.1 ∈ A := mem_union_left _ (hLow hx)
      have hyA : H * p.2 ∈ A := mem_union_right _ (mem_image_of_mem _ (hLow hy))
      exact mem_coe.mpr (mem_image.mpr ⟨(_, _), mem_product.mpr
        ⟨mem_image_of_mem _ hyA, mem_image_of_mem _ hxA⟩, by simp⟩)
    · intro p hp q hq he
      obtain ⟨hp₁, _⟩ := mem_product.mp (mem_coe.mp hp)
      obtain ⟨hq₁, _⟩ := mem_product.mp (mem_coe.mp hq)
      have he' : scaleDigits 1 H (p.1, q.2) = scaleDigits 1 H (q.1, p.2) := by
        simp only [scaleDigits, one_mul]
        dsimp at he
        exact_mod_cast (show (p.1 : ℤ) + H * q.2 = q.1 + H * p.2 by omega)
      have h := scaleDigits_inj (x := (p.1, q.2)) (y := (q.1, p.2)) (by decide : 0 < 1) (hSmall hp₁) (hSmall hq₁) he'
      exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2.symm

/-- At exponent one half these supports meet all three strict middle hypotheses.
Their realized frozen defects already occupy at least one in 6561 ambient
integers in cardinality, for every choice of the approximating progression. -/
theorem middle_progression_cost_obstruction (k : ℕ) (hk : 649 ≤ k) :
    let M := (3 * k) ^ 8
    let N := k ^ 4
    let J := Icc 1 (12 * N)
    let A := J ∪ J.image (fun i => 512 * N * i)
    let P : Polynomial ℤ := Polynomial.X ^ 3
    2 ≤ M ∧ A ⊆ Icc 1 M ∧
      (M : ℝ) ^ (3 / 8 : ℝ) < A.card ∧ (A.card : ℝ) < (M : ℝ) ^ (5 / 8 : ℝ) ∧
      (M : ℝ) ^ (3 / 8 : ℝ) * A.card <
        ((supportDifferences (A.image (fun i : ℕ => (i : ℤ)))).card : ℝ) ∧
      k ^ 8 ≤ (defects (frozenCollisions P A)).card ∧
      ∀ r q L : ℕ, 0 < q →
        let U := (range (L + 1)).image (fun j => r + q * j)
        k ^ 8 ≤ ((A \ U).card + 1) ^ 8 * (2 * (8 * L / progressionPeriod P r q) + 1) := by
  let N := k ^ 4
  let H := 512 * N
  let J := Icc 1 (12 * N)
  let A := J ∪ J.image (fun i => H * i)
  let M := (3 * k) ^ 8
  have hk₀ : 0 < k := by omega
  have hN : 0 < N := Nat.pow_pos hk₀
  have hH : 24 * N < H := by dsimp [H]; omega
  obtain ⟨hDef, hDiff⟩ := cube_two_scale_many_frozen_defects N H hH
  have hN₂ : N ^ 2 = k ^ 8 := by dsimp [N]; ring
  rw [hN₂] at hDef hDiff
  have hJcard : J.card = 12 * N := by simp [J]
  have hAc : 12 * N ≤ A.card ∧ A.card ≤ 24 * N := by
    have h₁ := card_le_card (subset_union_left (s₂ := J.image (fun i => H * i)) (s₁ := J))
    have h₂ := card_union_le J (J.image (fun i => H * i))
    have h₃ : (J.image (fun i => H * i)).card ≤ J.card := card_image_le
    dsimp only [A]
    omega
  have hM : 2 ≤ M := by
    exact (by decide : 2 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left (by omega) _)
  have hBox : A ⊆ Icc 1 M := by
    have hTop : H * (12 * N) ≤ M := by
      dsimp [H, N, M]
      ring_nf
      omega
    have hJtop : 12 * N ≤ H * (12 * N) := Nat.le_mul_of_pos_left _ (by omega)
    intro a ha
    rcases mem_union.mp ha with hj | hj
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (hJtop.trans hTop)⟩
    · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨Nat.mul_pos (by omega) (mem_Icc.mp hjJ).1,
        (Nat.mul_le_mul_left H (mem_Icc.mp hjJ).2).trans hTop⟩
  have hPower (s : ℝ) : (M : ℝ) ^ s = (3 * (k : ℝ)) ^ (8 * s) := by
    dsimp [M]
    push_cast
    exact (Real.rpow_natCast_mul (by positivity) 8 s).symm
  have hLo : (M : ℝ) ^ (3 / 8 : ℝ) = (3 * (k : ℝ)) ^ 3 := by rw [hPower]; norm_num
  have hHi : (M : ℝ) ^ (5 / 8 : ℝ) = (3 * (k : ℝ)) ^ 5 := by rw [hPower]; norm_num
  have hk' : (648 : ℝ) < k := by exact_mod_cast (show 648 < k by omega)
  have hkPow (n : ℕ) : 0 < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk₀) n
  have hLowCard : 12 * (k : ℝ) ^ 4 ≤ A.card := by exact_mod_cast hAc.1
  have hHighCard : (A.card : ℝ) ≤ 24 * (k : ℝ) ^ 4 := by exact_mod_cast hAc.2
  refine ⟨hM, hBox, ?_, ?_, ?_, hDef, fun r q L hq =>
    hDef.trans (frozen_defects_with_outliers _ A r q L hq)⟩
  · change (M : ℝ) ^ _ < A.card
    rw [hLo]
    refine lt_of_lt_of_le ?_ hLowCard
    nlinarith only [mul_pos (sub_pos.mpr hk') (hkPow 3), hkPow 3]
  · change (A.card : ℝ) < (M : ℝ) ^ _
    rw [hHi]
    apply hHighCard.trans_lt
    nlinarith only [mul_pos (sub_pos.mpr hk') (hkPow 4), hkPow 4]
  · change (M : ℝ) ^ _ * A.card < _
    rw [hLo]
    calc
      _ ≤ (3 * (k : ℝ)) ^ 3 * (24 * (k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hHighCard (by positivity)
      _ < (k : ℝ) ^ 8 := by nlinarith only [mul_pos (sub_pos.mpr hk') (hkPow 7)]
      _ ≤ _ := by exact_mod_cast hDiff

/-- Even allowing a constant and choosing the progression after seeing the
support, the product of the two losses has no uniform middle-support bound. -/
theorem no_uniform_middle_progression_cost :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ) ^ (3 / 8 : ℝ) < A.card → (A.card : ℝ) < (M : ℝ) ^ (5 / 8 : ℝ) →
      (M : ℝ) ^ (3 / 8 : ℝ) * A.card <
        ((supportDifferences (A.image (fun i : ℕ => (i : ℤ)))).card : ℝ) →
      ∃ r q L : ℕ, 0 < q ∧
        let U := (range (L + 1)).image (fun j => r + q * j)
        ((((A \ U).card + 1) ^ 8 * (2 * (8 * L / progressionPeriod (Polynomial.X ^ 3) r q) + 1) : ℕ) : ℝ)
          ≤ C * (M : ℝ) ^ (1 / 8 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * C)
  let k := max n 649
  have hk : 649 ≤ k := le_max_right _ _
  have hk' : 3 * C < (k : ℝ) := hn.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨hM, hA, hLo, hHi, hDiff, _, hCost⟩ := middle_progression_cost_obstruction k hk
  obtain ⟨r, q, L, hq, hUpper⟩ := hC _ hM _ hA hLo hHi hDiff
  have h := (Nat.cast_le.mpr (hCost r q L hq)).trans hUpper
  have hRoot : (((3 * k) ^ 8 : ℕ) : ℝ) ^ (1 / 8 : ℝ) = 3 * (k : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [hRoot, Nat.cast_pow] at h
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hSq := pow_le_pow_right₀ hk₁ (by decide : 2 ≤ 8)
  nlinarith only [h, hSq, mul_pos (sub_pos.mpr hk') (show 0 < (k : ℝ) by positivity)]

/-- The remaining energy estimate concerns only the shifts realized by the
frozen collisions in a cover of their signed defects. -/
def MiddleSupportDefectBudget : Prop :=
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
      (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
      (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
        ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
      ∃ L : Finset (Finset ℤ),
        (∀ z ∈ frozenCollisions P A, ∃ I ∈ L, (firstPairAndDefect z).2 ∈ I) ∧
        defectLayerRootSum P (frozenCollisions P A) L ≤
          B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4

theorem frozen_of_middle_defect_budget (hBudget : MiddleSupportDefectBudget) : FrozenStatement := by
  classical
  apply frozen_of_middle_support
  all_goals
    intro P hP ε hε hHalf
    obtain ⟨B, hB, hBudget'⟩ := hBudget P hP ε hε hHalf
    obtain ⟨C, hC, hCount⟩ := card_le_of_defect_cover_budget P hP ε hε
    refine ⟨C * B, mul_pos hC hB, ?_⟩
    intro M hM A hA _ hLo hHi hDiff _ W wt disjointTerms clean indices
    let S := clean.filter (fun z => (indices z).card = 8 ∧ (∑ i, z.1 i) ≠ ∑ i, z.2 i)
    change (S.card : ℝ) ≤ _
    have hCard : S.card ≤ (frozenCollisions P A).card := by
      apply card_le_card_of_surjOn forgetSupport
      intro z hz
      obtain ⟨hz, hLast⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨hz, hPair⟩ := mem_filter.mp hz
      obtain ⟨hz, hWeight, hDisjoint⟩ := mem_filter.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hz
      let t : (Fin 4 → ↥A) × (Fin 4 → ↥A) :=
        (fun i => ⟨z.1 i, Fintype.mem_piFinset.mp hx i⟩,
         fun i => ⟨z.2 i, Fintype.mem_piFinset.mp hy i⟩)
      exact ⟨t, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hWeight, hDisjoint, hPair, hLast⟩), rfl⟩
    obtain ⟨L, hCover, hEnergy⟩ := hBudget' M hM A hA hLo hHi hDiff
    exact (Nat.cast_le.mpr hCard).trans
      (hCount M hM A hA (frozenCollisions P A) L B
        (fun _ hz => (mem_filter.mp hz).2.1) hCover hEnergy)

open MeasureTheory WeycherDiagonalMoment

noncomputable def cubicWeylSum (P : Polynomial ℤ) (A : Finset ℕ) : ℝ → ℂ :=
  charSum A (fun x => P.eval (x : ℤ))

private noncomputable abbrev unitFrequencyMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

noncomputable def cubicLargeValues (P : Polynomial ℤ) (A : Finset ℕ) (u : ℝ) : ℝ :=
  unitFrequencyMeasure.real {t | u ≤ ‖cubicWeylSum P A t‖}

/-- Weak eighth moment above the height paid for by the fourth moment. -/
def MiddleCubicLargeValues : Prop :=
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
      (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
      (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
        ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
      ∀ u : ℝ, 0 < u → (A.card : ℝ) ^ 3 ≤ u ^ 4 →
        u ^ 8 * cubicLargeValues P A u ≤ B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 5

private theorem continuous_cubicWeylSum (P : Polynomial ℤ) (A : Finset ℕ) :
    Continuous (cubicWeylSum P A) := by
  unfold cubicWeylSum charSum mode
  fun_prop

theorem cubicWeylSum_norm_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ‖cubicWeylSum P A t‖ ≤ A.card := by
  unfold cubicWeylSum charSum
  refine (norm_sum_le _ _).trans ?_
  simp [mode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem finite_weyl_moment {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (f : ι → ℤ) (k : ℕ) :
    ∫ t, ‖charSum A f t‖ ^ (2 * k) ∂unitFrequencyMeasure =
      let T := Fintype.piFinset fun _ : Fin k => A
      (((T ×ˢ T).filter (fun z => (∑ i, f (z.1 i)) = ∑ i, f (z.2 i))).card : ℝ) := by
  classical
  let T := Fintype.piFinset fun _ : Fin k => A
  let v (p : Fin k → ι) := ∑ i, f (p i)
  have hpow (t : ℝ) : charSum A f t ^ k = charSum T v t := by
    unfold charSum
    rw [sum_pow']
    refine sum_congr rfl fun p _ => ?_
    simp only [mode, ← Complex.exp_sum, v, Int.cast_sum, sum_mul]
  change (∫ t in Set.Icc (0 : ℝ) 1, _) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← collision_energy T v]
  apply intervalIntegral.integral_congr
  intro t _
  change ‖charSum A f t‖ ^ (2 * k) = ‖charSum T v t‖ ^ 2
  rw [← hpow, norm_pow, ← pow_mul, Nat.mul_comm]

theorem cubic_even_moment_eq_collision_count (P : Polynomial ℤ) (A : Finset ℕ) (k : ℕ) :
    ∫ t, ‖cubicWeylSum P A t‖ ^ (2 * k) ∂unitFrequencyMeasure =
      (polynomialCollisionCount P A k : ℝ) := by
  classical
  let f (a : ↥A) := P.eval ((a : ℕ) : ℤ)
  have hsum (t : ℝ) : cubicWeylSum P A t = charSum univ f t :=
    (sum_finset_coe (fun a : ℕ => mode (P.eval (a : ℤ)) t) A).symm
  simp_rw [hsum]
  rw [finite_weyl_moment]
  simp only [Fintype.piFinset_univ, univ_product_univ]
  rfl

private theorem cubic_fourth_moment_le (P : Polynomial ℤ) (A : Finset ℕ) :
    ∫ t, ‖cubicWeylSum P A t‖ ^ 4 ∂unitFrequencyMeasure ≤ (pairWeightEnergy P A : ℝ) := by
  rw [show 4 = 2 * 2 by decide, cubic_even_moment_eq_collision_count]
  exact Nat.cast_le.mpr (GoldbachCubicSelectedPairs.polynomialCollisionCount_two_le_pairWeightEnergy P A)

/-- Propagate a weak bound through finitely many multiplicative heights.
The lower endpoint uses the fourth moment. -/
private theorem eighth_le_of_large_values {F : ℝ → ℝ} (hc : Continuous F)
    (hF : ∀ t, 0 ≤ F t) {a r B : ℝ} (ha : 0 < a) (hr : 1 ≤ r)
    (K : ℕ) (hTop : ∀ t, F t ≤ a * r ^ K)
    (hw : ∀ u, a ≤ u → u ^ 8 * unitFrequencyMeasure.real {t | u ≤ F t} ≤ B) :
    ∫ t, F t ^ 8 ∂unitFrequencyMeasure ≤
      a ^ 4 * (∫ t, F t ^ 4 ∂unitFrequencyMeasure) + K * (r ^ 8 * B) := by
  let μ := unitFrequencyMeasure
  let cap (u t : ℝ) := min (F t ^ 8) (u ^ 8)
  have hCap (u) : Integrable (cap u) μ :=
    ((hc.pow 8).min continuous_const).integrableOn_Icc
  have hInit : ∫ t, cap a t ∂μ ≤ a ^ 4 * ∫ t, F t ^ 4 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hCap a) (((hc.pow 4).const_mul _).integrableOn_Icc) fun t => ?_
    change min _ _ ≤ _
    rcases le_total (F t) a with h | h
    · calc
        _ ≤ F t ^ 8 := min_le_left _ _
        _ = F t ^ 4 * F t ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hF t) h 4) (by positivity)
    · calc
        _ ≤ a ^ 8 := min_le_right _ _
        _ = a ^ 4 * a ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h 4) (by positivity)
  have hStep (u : ℝ) (hu : a ≤ u) :
      ∫ t, cap (u * r) t ∂μ ≤ (∫ t, cap u t ∂μ) + r ^ 8 * B := by
    let E := {t | u ≤ F t}
    have hE : MeasurableSet E := isClosed_le continuous_const hc |>.measurableSet
    let g := E.indicator (fun _ : ℝ => (u * r) ^ 8)
    have hg : Integrable g μ := (integrable_const _).indicator hE
    calc
      _ ≤ ∫ t, cap u t + g t ∂μ := by
        refine integral_mono (hCap _) ((hCap _).add hg) fun t => ?_
        by_cases ht : u ≤ F t
        · have hm : 0 ≤ cap u t := le_min (by positivity) (by positivity)
          simpa only [g, Set.indicator_of_mem (show t ∈ E from ht)] using
            (min_le_right (F t ^ 8) ((u * r) ^ 8)).trans (le_add_of_nonneg_left hm)
        · have hm := pow_le_pow_left₀ (hF t) (le_of_not_ge ht) 8
          simpa only [cap, g, Set.indicator_of_notMem (show t ∉ E from ht), add_zero,
            min_eq_left hm] using (min_le_left (F t ^ 8) ((u * r) ^ 8))
      _ = (∫ t, cap u t ∂μ) + r ^ 8 * (u ^ 8 * μ.real E) := by
        rw [integral_add (hCap _) hg, show (∫ t, g t ∂μ) = _ from integral_indicator_const _ hE]
        simp only [smul_eq_mul, mul_pow]
        ring
      _ ≤ _ := by gcongr; exact hw u hu
  have hLevels (j : ℕ) : ∫ t, cap (a * r ^ j) t ∂μ ≤
      a ^ 4 * (∫ t, F t ^ 4 ∂μ) + j * (r ^ 8 * B) := by
    induction j with
    | zero => simpa using hInit
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      have hj := hStep (a * r ^ j) (le_mul_of_one_le_right ha.le (one_le_pow₀ hr))
      push_cast
      linarith only [ih, hj]
  have hEnd (t) : cap (a * r ^ K) t = F t ^ 8 :=
    min_eq_left (pow_le_pow_left₀ (hF t) (hTop t) 8)
  simpa only [hEnd] using hLevels K

/-- The high-level estimate supplies half the ambient exponent. The spacing
of the heights spends the other half, uniformly in the middle support. -/
theorem frozen_of_middle_cubic_large_values (hLarge : MiddleCubicLargeValues) : FrozenStatement := by
  classical
  apply frozen_of_middle_support
  all_goals
    intro P hP ε hε hHalf
    obtain ⟨B, hB, hw⟩ := hLarge P hP ε hε hHalf
    obtain ⟨C, hC, hFour⟩ := pairWeightEnergy_le P hP.ge ε hε
    obtain ⟨K, hK⟩ := exists_nat_ge (16 / ε)
    refine ⟨C + K * B, by positivity, ?_⟩
    intro M hM A hA _ hLo hHi hDiff _ W wt disjointTerms clean indices
    let n : ℝ := A.card
    let a := n ^ (3 / 4 : ℝ)
    let r := (M : ℝ) ^ (ε / 16)
    have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hn₁ : 1 ≤ n := (Real.one_le_rpow hM₁ (by positivity : 0 ≤ 3 * ε / 4)).trans hLo.le
    have hnM : n ≤ M := by
      have hc := card_le_card hA
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact Nat.cast_le.mpr hc
    have ha : 1 ≤ a := Real.one_le_rpow hn₁ (by norm_num)
    have hr : 1 ≤ r := Real.one_le_rpow hM₁ (by positivity)
    have hPow : a ^ 4 = n ^ 3 := by
      dsimp only [a]
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ n)]
      norm_num
    have hrK : (M : ℝ) ≤ r ^ K := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      conv_lhs => rw [← Real.rpow_one (M : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le hM₁
      have hk := (div_le_iff₀ hε).mp hK
      linarith
    have hr8 : r ^ 8 = (M : ℝ) ^ (ε / 2) := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    have hUpper := eighth_le_of_large_values (continuous_cubicWeylSum P A).norm
      (fun t => norm_nonneg _) (zero_lt_one.trans_le ha) hr K
      (fun t => (cubicWeylSum_norm_le P A t).trans
        ((hnM.trans hrK).trans (le_mul_of_one_le_left (by positivity) ha)))
      (fun u hu => hw M hM A hA hLo hHi hDiff u (zero_lt_one.trans_le (ha.trans hu))
        (hPow ▸ pow_le_pow_left₀ (zero_le_one.trans ha) hu 4))
    have hMoment := (cubic_fourth_moment_le P A).trans (hFour M hM A hA)
    have hMul : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
      congr 1
      ring
    have hCount : ((clean.filter (fun z => (indices z).card = 8 ∧
        (∑ i, z.1 i) ≠ ∑ i, z.2 i)).card : ℝ) ≤
        ∫ t, ‖cubicWeylSum P A t‖ ^ 8 ∂unitFrequencyMeasure := by
      rw [show 8 = 2 * 4 by decide, cubicWeylSum, finite_weyl_moment]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro z hz
      obtain ⟨hz, _⟩ := mem_filter.mp hz
      obtain ⟨hz, _⟩ := mem_filter.mp hz
      obtain ⟨hz, he, _⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, he⟩
    refine hCount.trans (hUpper.trans ?_)
    rw [hPow, hr8]
    calc
      _ ≤ n ^ 3 * (C * (M : ℝ) ^ ε * n ^ 2) +
          K * ((M : ℝ) ^ (ε / 2) * (B * (M : ℝ) ^ (ε / 2) * n ^ 5)) := by gcongr
      _ = (C + K * B) * (M : ℝ) ^ ε * n ^ 5 := by
        linear_combination (K : ℝ) * B * n ^ 5 * hMul

/-- Chebyshev at each height uses the same unit-frequency measure as the count. -/
private theorem cubicLargeValues_le_moment (P : Polynomial ℤ) (A : Finset ℕ) (k : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * cubicLargeValues P A u ≤ ∫ t, ‖cubicWeylSum P A t‖ ^ k ∂unitFrequencyMeasure := by
  let E := {t | u ≤ ‖cubicWeylSum P A t‖}
  have hc := (continuous_cubicWeylSum P A).norm
  have hE : MeasurableSet E := (isClosed_le continuous_const hc).measurableSet
  let μ := unitFrequencyMeasure
  calc
    _ = ∫ t, E.indicator (fun _ : ℝ => u ^ k) t ∂μ := by
      rw [integral_indicator_const _ hE]
      exact mul_comm _ _
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hE) (hc.pow k).integrableOn_Icc
      intro t
      by_cases ht : t ∈ E
      · rw [Set.indicator_of_mem ht]
        exact pow_le_pow_left₀ hu ht k
      · rw [Set.indicator_of_notMem ht]
        exact pow_nonneg (norm_nonneg _) _

/-- The lower band of the proposed high-level estimate holds for every support. -/
theorem cubicLargeValues_fourth_band (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ u : ℝ, 0 ≤ u →
      u ^ 4 ≤ (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 3 →
      u ^ 8 * cubicLargeValues P A u ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hBound⟩ := pairWeightEnergy_le P hP.ge (ε / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA u hu hHeight
  have h4 := ((cubicLargeValues_le_moment P A 4 hu).trans (cubic_fourth_moment_le P A)).trans
    (hBound M hM A hA)
  have hEx : (M : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) = (M : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
    congr 1
    ring
  calc
    _ = u ^ 4 * (u ^ 4 * cubicLargeValues P A u) := by ring
    _ ≤ ((M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 3) *
        (C * (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 2) :=
      mul_le_mul hHeight h4 (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (by positivity)
    _ = _ := by rw [← hEx]; ring

/-- Cut the frequency sum into two pieces before taking its eighth power.
Only differences internal to each piece enter the bound. -/
theorem cubic_eighth_moment_union (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ B D : Finset ℕ, B ∪ D ⊆ Icc 1 M →
      (∫ t, ‖cubicWeylSum P (B ∪ D) t‖ ^ 8 ∂unitFrequencyMeasure) ≤ C * (M : ℝ) ^ η *
          ((supportDifferences (B.image (fun n : ℕ => (n : ℤ)))).card +
           (supportDifferences (D.image (fun n : ℕ => (n : ℤ)))).card : ℝ) *
          ((B ∪ D).card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, he⟩ := full_count_le_difference P hP η hη
  refine ⟨256 * C, by positivity, ?_⟩
  intro M hM B D hBD
  let T := D \ B
  let S := cubicWeylSum P
  let μ := unitFrequencyMeasure
  have hsum (t : ℝ) : S (B ∪ D) t = S B t + S T t := by
    have heq : B ∪ T = B ∪ D := by ext x; simp [T]
    rw [← heq]
    exact sum_union (disjoint_sdiff_self_right)
  have hPoint (t : ℝ) : ‖S (B ∪ D) t‖ ^ 8 ≤ 256 * (‖S B t‖ ^ 8 + ‖S T t‖ ^ 8) := by
    rw [hsum]
    let b := ‖S B t‖
    let d := ‖S T t‖
    have h : b + d ≤ 2 * max b d := by linarith [le_max_left b d, le_max_right b d]
    calc
      _ ≤ (2 * max b d) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans h) _
      _ = 256 * (max b d) ^ 8 := by ring
      _ ≤ _ := by
        rcases le_total b d with h | h
        · rw [max_eq_right h]
          dsimp only [d]
          nlinarith only [show 0 ≤ ‖S B t‖ ^ 8 by positivity]
        · rw [max_eq_left h]
          dsimp only [b]
          nlinarith only [show 0 ≤ ‖S T t‖ ^ 8 by positivity]
  have hInt (X : Finset ℕ) : Integrable (fun t => ‖S X t‖ ^ 8) μ :=
    ((continuous_cubicWeylSum P X).norm.pow 8).integrableOn_Icc
  have hMoment (X : Finset ℕ) (hx : X ⊆ B ∪ D) :
      ∫ t, ‖S X t‖ ^ 8 ∂μ ≤ C * (M : ℝ) ^ η *
        (supportDifferences (X.image (fun n : ℕ => (n : ℤ)))).card * ((B ∪ D).card : ℝ) ^ 4 := by
    change ∫ t, ‖charSum X (fun x => P.eval (x : ℤ)) t‖ ^ (2 * 4) ∂unitFrequencyMeasure ≤ _
    rw [finite_weyl_moment]
    exact (he M hM X (hx.trans hBD)).trans (by gcongr)
  have hMono : (∫ t, ‖S T t‖ ^ 8 ∂μ) ≤ ∫ t, ‖S D t‖ ^ 8 ∂μ :=
    full_eighth_mono (sdiff_subset : T ⊆ D) _
  calc
    _ ≤ ∫ t, 256 * (‖S B t‖ ^ 8 + ‖S T t‖ ^ 8) ∂μ :=
      integral_mono (hInt _) (((hInt B).add (hInt T)).const_mul _) hPoint
    _ = 256 * ((∫ t, ‖S B t‖ ^ 8 ∂μ) + ∫ t, ‖S T t‖ ^ 8 ∂μ) := by
      rw [integral_const_mul, integral_add (hInt B) (hInt T)]
    _ ≤ _ := by
      have hb := hMoment B subset_union_left
      have hd := hMono.trans (hMoment D subset_union_right)
      linarith only [hb, hd]

private theorem interval_dilate_differences (R H : ℕ) :
    (supportDifferences (((Icc 1 R).image (fun i => H * i)).image
      (fun i : ℕ => (i : ℤ)))).card ≤ 2 * R + 1 := by
  let I := Icc (-(R : ℤ)) R
  have hs : supportDifferences (((Icc 1 R).image (fun i => H * i)).image
      (fun i : ℕ => (i : ℤ))) ⊆ I.image (fun z => (H : ℤ) * z) := by
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
    have repr {v : ℤ} (hv : v ∈ ((Icc 1 R).image (fun i => H * i)).image
        (fun i : ℕ => (i : ℤ))) : ∃ i ∈ Icc 1 R, v = (H : ℤ) * i := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      exact ⟨i, hi, Nat.cast_mul _ _⟩
    obtain ⟨i, hi, hx⟩ := repr (mem_product.mp hxy).1
    obtain ⟨j, hj, hy⟩ := repr (mem_product.mp hxy).2
    refine mem_image.mpr ⟨(i : ℤ) - j, mem_Icc.mpr ?_, ?_⟩
    · obtain ⟨_, hi⟩ := mem_Icc.mp hi
      obtain ⟨_, hj⟩ := mem_Icc.mp hj
      omega
    · rw [hx, hy, mul_sub]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simp [I, Int.card_Icc]
  omega

/-- The whole eighth moment on the two-scale interval support, for every
cubic and every dilation fitting in the box. -/
theorem cubic_eighth_moment_two_scale_interval (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ R H : ℕ, 0 < R →
      let J := Icc 1 R
      let A := J ∪ J.image (fun i => H * i)
      A ⊆ Icc 1 M →
        (∫ t, ‖cubicWeylSum P A t‖ ^ 8 ∂unitFrequencyMeasure) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hUnion⟩ := cubic_eighth_moment_union P hP.ge η hη
  refine ⟨6 * C, by positivity, ?_⟩
  intro M hM R H hR J A hA
  have hJ : J.card = R := by simp [J, Nat.card_Icc]
  have hSize : R ≤ A.card := hJ ▸ card_le_card (show J ⊆ A from subset_union_left)
  have hLeft : (supportDifferences (J.image (fun i : ℕ => (i : ℤ)))).card ≤ 2 * R + 1 := by
    simpa only [one_mul, image_id'] using interval_dilate_differences R 1
  have hRight := interval_dilate_differences R H
  have hCost : ((supportDifferences (J.image (fun i : ℕ => (i : ℤ)))).card +
      (supportDifferences ((J.image (fun i => H * i)).image (fun i : ℕ => (i : ℤ)))).card : ℝ)
      ≤ 6 * (A.card : ℝ) := by
    exact_mod_cast (show _ + _ ≤ 6 * A.card by dsimp only [J] at *; omega)
  refine (hUnion M hM J _ hA).trans ?_
  calc
    _ ≤ C * (M : ℝ) ^ η * (6 * (A.card : ℝ)) * (A.card : ℝ) ^ 4 := by gcongr
    _ = _ := by ring

/-- The unfiltered collision count and every level on the obstruction family
obey the fifth-power estimate with the same constant. -/
theorem cubic_two_scale_count_and_large_values (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ R H : ℕ, 0 < R →
      let J := Icc 1 R
      let A := J ∪ J.image (fun i => H * i)
      A ⊆ Icc 1 M →
        (polynomialCollisionCount P A 4 : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 5 ∧
        ∀ u : ℝ, 0 ≤ u → u ^ 8 * cubicLargeValues P A u ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, he⟩ := cubic_eighth_moment_two_scale_interval P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM R H hR J A hA
  have h := he M hM R H hR hA
  change (∫ t, ‖cubicWeylSum P A t‖ ^ 8 ∂unitFrequencyMeasure) ≤ _ at h
  refine ⟨?_, fun u hu => (cubicLargeValues_le_moment P A 8 hu).trans h⟩
  rwa [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count] at h

/-- It suffices to test high levels on supports for which every two-piece
decomposition has large total internal difference set. -/
theorem middle_cubic_large_values_of_high_levels
    (hPeaks : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
        (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
        (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
        (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
          ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
        (∀ U V : Finset ℕ, U ∪ V = A → (M : ℝ) ^ (ε / 4) * A.card <
          ((supportDifferences (U.image (fun n : ℕ => (n : ℤ)))).card +
           (supportDifferences (V.image (fun n : ℕ => (n : ℤ)))).card : ℝ)) →
        ∀ u : ℝ, 0 < u → (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 3 < u ^ 4 →
          u ^ 8 * cubicLargeValues P A u ≤ B * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 5) :
    MiddleCubicLargeValues := by
  classical
  intro P hP ε hε hHalf
  obtain ⟨B, hB, hPeak⟩ := hPeaks P hP ε hε hHalf
  obtain ⟨C, hC, hBand⟩ := cubicLargeValues_fourth_band P hP ε hε
  obtain ⟨D, hD, hUnion⟩ := cubic_eighth_moment_union P hP.ge (ε / 4) (by positivity)
  refine ⟨max (max B C) D, by positivity, ?_⟩
  intro M hM A hA hLo hHi hDiff u hu _
  have raise (b : ℝ) (hb : b ≤ max (max B C) D)
      (h : u ^ 8 * cubicLargeValues P A u ≤ b * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 5) :
      u ^ 8 * cubicLargeValues P A u ≤ max (max B C) D * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 5 :=
    h.trans (by gcongr)
  by_cases hHeight : u ^ 4 ≤ (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 3
  · exact raise C ((le_max_right _ _).trans (le_max_left _ _)) (hBand M hM A hA u hu.le hHeight)
  by_cases hSplit : ∀ U V : Finset ℕ, U ∪ V = A → (M : ℝ) ^ (ε / 4) * A.card <
      ((supportDifferences (U.image (fun n : ℕ => (n : ℤ)))).card +
       (supportDifferences (V.image (fun n : ℕ => (n : ℤ)))).card : ℝ)
  · exact raise B ((le_max_left _ _).trans (le_max_left _ _))
      (hPeak M hM A hA hLo hHi hDiff hSplit u hu (lt_of_not_ge hHeight))
  push Not at hSplit
  obtain ⟨U, V, heq, hc⟩ := hSplit
  have hMoment := hUnion M hM U V (heq ▸ hA)
  rw [heq] at hMoment
  have hEx : (M : ℝ) ^ (ε / 4) * (M : ℝ) ^ (ε / 4) = (M : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
    congr 1
    ring
  apply raise D (le_max_right _ _)
  refine ((cubicLargeValues_le_moment P A 8 hu.le).trans hMoment).trans ?_
  calc
    _ ≤ D * (M : ℝ) ^ (ε / 4) * ((M : ℝ) ^ (ε / 4) * A.card) * (A.card : ℝ) ^ 4 := by gcongr
    _ = _ := by rw [← hEx]; ring

end GoldbachCubicDifferenceSupport

namespace GoldbachCubicDifferenceSupport

open Finset GoldbachCubicSelectedPairs MeasureTheory

/-- The two progressions have the same step and may be sampled arbitrarily. -/
def InTwoResidueWindows (A : Finset ℕ) (q L : ℕ) (a b : ℤ) : Prop :=
  ∀ x ∈ A, ∃ j ∈ Icc (0 : ℤ) L, (x : ℤ) = a + q * j ∨ (x : ℤ) = b + q * j

private theorem two_residue_row (P : Polynomial ℤ) {A : Finset ℕ} {q L k : ℕ} {a b : ℤ}
    (hA : InTwoResidueWindows A q L a b)
    (hSlope : (q : ℤ) ∣ P.derivative.eval b - P.derivative.eval a) (v : Fin k → ↥A) :
    ∃ m j t : ℤ, m ∈ Icc 0 (k : ℤ) ∧ j ∈ Icc 0 ((k : ℤ) * L) ∧
      linearSum v = k * a + (b - a) * m + q * j ∧
      polynomialSum P v = k * P.eval a + (P.eval b - P.eval a) * m +
        q * P.derivative.eval a * j + (q : ℤ) ^ 2 * t := by
  classical
  have atBase (c j : ℤ) (hc : (q : ℤ) ∣ P.derivative.eval c - P.derivative.eval a) :
      ∃ t : ℤ, P.eval (c + q * j) = P.eval c + q * P.derivative.eval a * j + (q : ℤ) ^ 2 * t := by
    obtain ⟨d, hd⟩ := hc
    obtain ⟨w, hw⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add c ((q : ℤ) * j)
    refine ⟨d * j + w * j ^ 2, ?_⟩
    linear_combination -hw + (q : ℤ) * j * hd
  have entry (i : Fin k) : ∃ m j t : ℤ, 0 ≤ m ∧ m ≤ 1 ∧ j ∈ Icc (0 : ℤ) L ∧
      ((v i : ℕ) : ℤ) = a + (b - a) * m + q * j ∧
      P.eval ((v i : ℕ) : ℤ) = P.eval a + (P.eval b - P.eval a) * m +
        q * P.derivative.eval a * j + (q : ℤ) ^ 2 * t := by
    obtain ⟨j, hj, h | h⟩ := hA _ (v i).property
    · obtain ⟨t, ht⟩ := atBase a j (by simp)
      exact ⟨0, j, t, by decide, by decide, hj, by simpa using h, by simpa [h] using ht⟩
    · obtain ⟨t, ht⟩ := atBase b j hSlope
      exact ⟨1, j, t, by decide, by decide, hj, by rw [h]; ring, by rw [h, ht]; ring⟩
  choose m j t hm₀ hm₁ hj hv hp using entry
  refine ⟨∑ i, m i, ∑ i, j i, ∑ i, t i, mem_Icc.mpr ⟨sum_nonneg (fun i _ => hm₀ i), ?_⟩,
    mem_Icc.mpr ⟨sum_nonneg (fun i _ => (mem_Icc.mp (hj i)).1), ?_⟩, ?_, ?_⟩
  · simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hm₁ i)
  · simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => (mem_Icc.mp (hj i)).2)
  · simp only [linearSum, hv, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  · simp only [polynomialSum, hp, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]

/-- The first congruence fixes the number of entries in each residue class.
The second forces the total linear defect into multiples of the squared step. -/
theorem two_residue_collision_defect (P : Polynomial ℤ) {A : Finset ℕ} {q L k : ℕ} {a b : ℤ}
    (hk : k < q) (hA : InTwoResidueWindows A q L a b)
    (hVal : IsCoprime (q : ℤ) (P.eval b - P.eval a))
    (hDer : IsCoprime (q : ℤ) (P.derivative.eval a))
    (hSlope : (q : ℤ) ∣ P.derivative.eval b - P.derivative.eval a)
    {v w : Fin k → ↥A} (hw : polynomialSum P v = polynomialSum P w) :
    ∃ d : ℤ, |d| ≤ ((k * L / q : ℕ) : ℤ) ∧
      linearSum v - linearSum w = (q : ℤ) ^ 2 * d := by
  obtain ⟨m, j, t, hm, hj, hv, hp⟩ := two_residue_row P hA hSlope v
  obtain ⟨n, i, s, hn, hi, hw', hp'⟩ := two_residue_row P hA hSlope w
  rw [hp, hp'] at hw
  have hq : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hk' : (k : ℤ) < q := by exact_mod_cast hk
  have hdvd : (q : ℤ) ∣ m - n := by
    apply hVal.dvd_of_dvd_mul_left
    refine ⟨P.derivative.eval a * (i - j) + q * (s - t), ?_⟩
    linear_combination hw
  have he : m = n := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd
    (abs_lt.mpr (by have := mem_Icc.mp hm; have := mem_Icc.mp hn; omega)))
  subst n
  have hjdvd : (q : ℤ) ∣ j - i := by
    apply hDer.dvd_of_dvd_mul_left
    refine ⟨s - t, ?_⟩
    apply mul_left_cancel₀ hq.ne'
    linear_combination hw
  obtain ⟨d, hd⟩ := hjdvd
  have hab : |j - i| ≤ (k : ℤ) * L := abs_le.mpr
    (by have := mem_Icc.mp hj; have := mem_Icc.mp hi; omega)
  refine ⟨d, ?_, ?_⟩
  · rw [hd, abs_mul, abs_of_pos hq, mul_comm] at hab
    rw [Int.natCast_ediv, Int.natCast_mul]
    exact (Int.le_ediv_iff_mul_le hq).mpr hab
  · rw [hv, hw']
    linear_combination (q : ℤ) * hd

/-- No collision with unequal index sums survives on these two residue windows. -/
theorem frozenCollisions_eq_empty_of_two_residue_windows (P : Polynomial ℤ)
    {A : Finset ℕ} {q L : ℕ} {a b : ℤ} (hq : 4 < q) (hL : 4 * L < q)
    (hA : InTwoResidueWindows A q L a b)
    (hVal : IsCoprime (q : ℤ) (P.eval b - P.eval a))
    (hDer : IsCoprime (q : ℤ) (P.derivative.eval a))
    (hSlope : (q : ℤ) ∣ P.derivative.eval b - P.derivative.eval a) :
    frozenCollisions P A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hf := (mem_filter.mp hz).2
  obtain ⟨d, hd, he⟩ := two_residue_collision_defect P hq hA hVal hDer hSlope hf.1
  rw [Nat.div_eq_of_lt hL] at hd
  have hd₀ : d = 0 := by simpa using hd
  rw [hd₀, mul_zero, sub_eq_zero] at he
  apply hf.2.2.2.2
  unfold linearSum at he
  exact_mod_cast he

/-- For the pure cube the opposite classes have the same derivative. -/
theorem cube_frozenCollisions_eq_empty_of_opposite_windows {A : Finset ℕ} {q L : ℕ} {a : ℤ}
    (hq : 4 < q) (hL : 4 * L < q) (hc : IsCoprime (q : ℤ) (6 * a))
    (hA : InTwoResidueWindows A q L a (-a)) :
    frozenCollisions (Polynomial.X ^ 3) A = ∅ := by
  have h6 : IsCoprime (q : ℤ) (2 * 3 : ℤ) := hc.of_mul_right_left
  have ha : IsCoprime (q : ℤ) a := hc.of_mul_right_right
  apply frozenCollisions_eq_empty_of_two_residue_windows _ hq hL hA
  · have h := (h6.of_mul_right_left.mul_right (ha.pow_right (n := 3))).neg_right
    convert h using 1
    simp
    ring
  · simpa [Polynomial.derivative_pow] using h6.of_mul_right_right.mul_right (ha.pow_right (n := 2))
  · simp [Polynomial.derivative_pow]

/-- The complete eighth moment costs one fixed-defect estimate for each
possible multiple of the squared step, including the zero defect. -/
theorem cubic_eighth_moment_two_residue_windows (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ (q L : ℕ) (a b : ℤ),
      4 < q → InTwoResidueWindows A q L a b → IsCoprime (q : ℤ) (P.eval b - P.eval a) →
      IsCoprime (q : ℤ) (P.derivative.eval a) → (q : ℤ) ∣ P.derivative.eval b - P.derivative.eval a →
      (∫ t, ‖cubicWeylSum P A t‖ ^ 8 ∂volume.restrict (Set.Icc 0 1)) ≤
        C * (M : ℝ) ^ η * (2 * ((4 * L / q : ℕ) : ℝ) + 1) * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C, hC, hBound⟩ := card_le_of_first_pairs_and_defects P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM A hA q L a b hq hW hVal hDer hSlope
  let R := 4 * L / q
  let I := Icc (-(R : ℤ)) R
  let D := I.image (fun d => (q : ℤ) ^ 2 * d)
  let K := (univ : Finset (↥A × ↥A)) ×ˢ D
  let S := (univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
    (fun z => polynomialSum P z.1 = polynomialSum P z.2)
  have hc := hBound M hM A hA S K (by
    intro z hz
    have he := (mem_filter.mp hz).2
    obtain ⟨d, hd, h⟩ := two_residue_collision_defect P hq hW hVal hDer hSlope he
    exact ⟨he, mem_product.mpr ⟨mem_univ _, mem_image.mpr ⟨d, mem_Icc.mpr (abs_le.mp hd), h.symm⟩⟩⟩)
  have hD : D.card ≤ 2 * R + 1 := card_image_le.trans (by simp [I, Int.card_Icc]; omega)
  have hK : K.card ≤ A.card ^ 2 * (2 * R + 1) := by
    simpa [K, pow_two] using Nat.mul_le_mul_left (A.card * A.card) hD
  rw [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count]
  change (S.card : ℝ) ≤ _
  refine hc.trans ?_
  calc
    _ ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 3 * ((A.card : ℝ) ^ 2 * (2 * (R : ℝ) + 1)) := by
      gcongr
      exact_mod_cast hK
    _ = _ := by dsimp only [R]; ring

/-- Removing at most half the level in points sends every large value to
a large value of the retained sum at half the height. -/
theorem cubicLargeValues_le_of_removing_points (P : Polynomial ℤ) {A B : Finset ℕ}
    (hB : B ⊆ A) {u : ℝ} (hOut : 2 * ((A \ B).card : ℝ) ≤ u) :
    cubicLargeValues P A u ≤ cubicLargeValues P B (u / 2) := by
  classical
  refine measureReal_mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) ?_ (by finiteness)
  intro t ht
  change u ≤ ‖cubicWeylSum P A t‖ at ht
  change u / 2 ≤ ‖cubicWeylSum P B t‖
  have he : cubicWeylSum P A t = cubicWeylSum P B t + cubicWeylSum P (A \ B) t := by
    conv_lhs => rw [← union_sdiff_of_subset hB]
    exact sum_union disjoint_sdiff_self_right
  rw [he] at ht
  linarith [norm_add_le (cubicWeylSum P B t) (cubicWeylSum P (A \ B) t),
    cubicWeylSum_norm_le P (A \ B) t]

/-- A two-residue subset can depend on the tested height. The omitted
points need only contribute at most half of that height. -/
theorem cubicLargeValues_two_residue_with_outliers (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ B ⊆ A,
      ∀ (q L : ℕ) (a b : ℤ), 4 < q → InTwoResidueWindows B q L a b →
      IsCoprime (q : ℤ) (P.eval b - P.eval a) → IsCoprime (q : ℤ) (P.derivative.eval a) →
      (q : ℤ) ∣ P.derivative.eval b - P.derivative.eval a → ∀ u : ℝ, 2 * ((A \ B).card : ℝ) ≤ u →
      u ^ 8 * cubicLargeValues P A u ≤
        C * (M : ℝ) ^ η * (2 * ((4 * L / q : ℕ) : ℝ) + 1) * (B.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hBound⟩ := cubic_eighth_moment_two_residue_windows P hP η hη
  refine ⟨256 * C, by positivity, ?_⟩
  intro M hM A hA B hB q L a b hq hW hVal hDer hSlope u hOut
  have hu : 0 ≤ u / 2 := by linarith [show (0 : ℝ) ≤ (A \ B).card by positivity]
  have h := (cubicLargeValues_le_moment P B 8 hu).trans
    (hBound M hM B (hB.trans hA) q L a b hq hW hVal hDer hSlope)
  calc
    _ ≤ u ^ 8 * cubicLargeValues P B (u / 2) := by
      gcongr
      exact cubicLargeValues_le_of_removing_points P hB hOut
    _ = 256 * ((u / 2) ^ 8 * cubicLargeValues P B (u / 2)) := by ring
    _ ≤ _ := by linarith only [h]

private def collisionEntries {U : Finset ℕ} (z : (Fin 4 → ↥U) × (Fin 4 → ↥U)) : Finset ℕ :=
  (univ.image (fun i => (z.1 i : ℕ))) ∪ (univ.image (fun i => (z.2 i : ℕ)))

private theorem collisionEntries_subset {U B : Finset ℕ} {z : (Fin 4 → ↥U) × (Fin 4 → ↥U)} :
    collisionEntries z ⊆ B ↔ (∀ i, (z.1 i : ℕ) ∈ B) ∧ (∀ i, (z.2 i : ℕ) ∈ B) := by
  simp [collisionEntries, union_subset_iff, image_subset_iff]

private theorem frozen_card_restrict (P : Polynomial ℤ) {B U : Finset ℕ} (hBU : B ⊆ U) :
    (frozenCollisions P B).card = ((frozenCollisions P U).filter (fun z => collisionEntries z ⊆ B)).card := by
  classical
  let up (f : Fin 4 → ↥B) (i : Fin 4) : ↥U := ⟨f i, hBU (f i).property⟩
  let lift (z : (Fin 4 → ↥B) × (Fin 4 → ↥B)) := (up z.1, up z.2)
  have hLift (z) : lift z ∈ frozenCollisions P U ↔ z ∈ frozenCollisions P B := by
    simp only [frozenCollisions, mem_filter, mem_univ, true_and]
    rfl
  refine card_bij (fun z _ => lift z) (fun z hz => mem_filter.mpr
    ⟨(hLift z).mpr hz, collisionEntries_subset.mpr ⟨fun i => (z.1 i).property, fun i => (z.2 i).property⟩⟩) ?_ ?_
  · intro z _ w _ h
    exact Prod.ext (funext fun i => Subtype.ext (congrArg (fun p => (p.1 i : ℕ)) h))
      (funext fun i => Subtype.ext (congrArg (fun p => (p.2 i : ℕ)) h))
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    obtain ⟨hv, hw⟩ := collisionEntries_subset.mp h
    let w : (Fin 4 → ↥B) × (Fin 4 → ↥B) := (fun i => ⟨(z.1 i : ℕ), hv i⟩,
      fun i => ⟨(z.2 i : ℕ), hw i⟩)
    have he : lift w = z := rfl
    exact ⟨w, (hLift w).mp (he ▸ hz), he⟩

/-- Each frozen collision belongs to precisely the samples containing its
eight distinct entries. This identity holds for every ambient support. -/
theorem frozenCollisions_sum_fixed_size (P : Polynomial ℤ) (U : Finset ℕ) {n : ℕ} (hn : 8 ≤ n) :
    ∑ B ∈ U.powersetCard n, (frozenCollisions P B).card =
      (frozenCollisions P U).card * (U.card - 8).choose (n - 8) := by
  classical
  let S := frozenCollisions P U
  let F := U.powersetCard n
  let r (B : Finset ℕ) (z : (Fin 4 → ↥U) × (Fin 4 → ↥U)) := collisionEntries z ⊆ B
  calc
    _ = ∑ B ∈ F, (S.bipartiteAbove r B).card :=
      sum_congr rfl (fun B hB => frozen_card_restrict P (mem_powersetCard.mp hB).1)
    _ = ∑ z ∈ S, (F.bipartiteBelow r z).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = ∑ _z ∈ S, (U.card - 8).choose (n - 8) := by
      refine sum_congr rfl fun z hz => ?_
      have hc : (collisionEntries z).card = 8 := (mem_filter.mp hz).2.2.2.2.1
      have hU : collisionEntries z ⊆ U := collisionEntries_subset.mpr
        ⟨fun i => (z.1 i).property, fun i => (z.2 i).property⟩
      exact (card_filter_powersetCard_subset _ _ _ hU (hc ▸ hn)).trans (by rw [hc])
    _ = _ := by simp [S]

private theorem sample_containment_le {M n : ℕ} (hM : 0 < M) (hnM : n ≤ M) (k : ℕ) (hk : k ≤ n) :
    ((M - k).choose (n - k) : ℝ) ≤ (M.choose n : ℝ) * ((n : ℝ) / M) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : k < n := hk
    have hkM : k < M := lt_of_lt_of_le hkN hnM
    have h1 : M - (k + 1) + 1 = M - k := by omega
    have h2 : n - (k + 1) + 1 = n - k := by omega
    have hstep := Nat.add_one_mul_choose_eq (M - (k + 1)) (n - (k + 1))
    rw [h1, h2] at hstep
    have hs : ((M - k : ℕ) : ℝ) * ((M - (k+1)).choose (n - (k+1)) : ℝ) =
        ((M - k).choose (n - k) : ℝ) * ((n-k : ℕ) : ℝ) := by exact_mod_cast hstep
    have hpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hpos' : (0 : ℝ) < (M - k : ℕ) := by exact_mod_cast (show 0 < M - k by omega)
    have hratio : ((n - k : ℕ) : ℝ) ≤ (n / (M : ℝ)) * ((M - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkN.le, Nat.cast_sub hkM.le, div_mul_eq_mul_div, le_div_iff₀ hpos]
      have hmn : (n : ℝ) ≤ M := by exact_mod_cast hnM
      nlinarith only [mul_le_mul_of_nonneg_left hmn (Nat.cast_nonneg (α := ℝ) k)]
    apply le_of_mul_le_mul_left _ hpos'
    calc
      _ = _ := hs
      _ ≤ ((M.choose n : ℝ) * ((n : ℝ) / M) ^ k) *
          ((n / (M : ℝ)) * ((M - k : ℕ) : ℝ)) :=
        mul_le_mul (ih hkN.le) hratio (by positivity) (by positivity)
      _ = _ := by ring

/-- At fixed cardinality, averaging the frozen count gains the cube of
the sampling density over the requested fifth-power bound. -/
theorem frozenCollisions_fixed_size_mean (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ n : ℕ, 8 ≤ n → n ≤ M →
      (∑ B ∈ (Icc 1 M).powersetCard n, ((frozenCollisions P B).card : ℝ)) ≤
        (M.choose n : ℝ) * (C * (M : ℝ) ^ η * (n : ℝ) ^ 5 * ((n : ℝ) / M) ^ 3) := by
  obtain ⟨C, hC, hBound⟩ := cubic_two_scale_count_and_large_values P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM n hn hnM
  let U := Icc 1 M
  have hUc : U.card = M := by simp [U, Nat.card_Icc]
  have hBox : (polynomialCollisionCount P U 4 : ℝ) ≤ C * (M : ℝ) ^ η * (M : ℝ) ^ 5 := by
    simpa [U, Nat.card_Icc] using (hBound M hM M 1 (by omega) (by simp)).1
  have hf : (frozenCollisions P U).card ≤ polynomialCollisionCount P U 4 := by
    exact card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩)
  have hId : (∑ B ∈ U.powersetCard n, ((frozenCollisions P B).card : ℝ)) =
      ((frozenCollisions P U).card : ℝ) * ((M - 8).choose (n - 8) : ℝ) := by
    exact_mod_cast (frozenCollisions_sum_fixed_size P U hn).trans (by rw [hUc])
  rw [hId]
  calc
    _ ≤ (C * (M : ℝ) ^ η * (M : ℝ) ^ 5) * ((M.choose n : ℝ) * ((n : ℝ) / M) ^ 8) :=
      mul_le_mul ((Nat.cast_le.mpr hf).trans hBox) (sample_containment_le (by omega) hnM 8 hn)
        (by positivity) (by positivity)
    _ = _ := by
      have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      field_simp

/-- On a uniform fixed-size sample, the proportion reaching a multiple K
of the fifth-power bound is at most the cubed sampling density divided by K. -/
theorem frozenCollisions_fixed_size_exceptional (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ n : ℕ, 8 ≤ n → n ≤ M → ∀ K : ℝ, 0 < K →
      let H := C * (M : ℝ) ^ η * (n : ℝ) ^ 5
      K * ((((Icc 1 M).powersetCard n).filter
        (fun B => K * H ≤ ((frozenCollisions P B).card : ℝ))).card : ℝ) ≤
        (M.choose n : ℝ) * ((n : ℝ) / M) ^ 3 := by
  classical
  obtain ⟨C, hC, hMean⟩ := frozenCollisions_fixed_size_mean P hP η hη
  refine ⟨C, hC, ?_⟩
  intro M hM n hn hnM K _ H
  let F := (Icc 1 M).powersetCard n
  let S := F.filter (fun B => K * H ≤ ((frozenCollisions P B).card : ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hH : 0 < H := by dsimp [H]; positivity
  apply le_of_mul_le_mul_right _ hH
  calc
    K * (S.card : ℝ) * H = ∑ _B ∈ S, K * H := by simp; ring
    _ ≤ ∑ B ∈ S, ((frozenCollisions P B).card : ℝ) :=
      sum_le_sum (fun B hB => (mem_filter.mp hB).2)
    _ ≤ ∑ B ∈ F, ((frozenCollisions P B).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := (hMean M hM n hn hnM).trans_eq (by dsimp only [H]; ring)

end GoldbachCubicDifferenceSupport

namespace GoldbachCubicDifferenceSupport

open Finset MeasureTheory WeycherDiagonalMoment GoldbachCubicSelectedPairs
open scoped ComplexConjugate

private theorem product_four_charSum (P : Polynomial ℤ) (B : Fin 4 → Finset ℕ) (t : ℝ) :
    (∏ i, cubicWeylSum P (B i) t) =
      charSum (Fintype.piFinset B) (fun v => ∑ i, P.eval (v i : ℤ)) t := by
  unfold cubicWeylSum charSum
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro v _
  simp only [mode, ← Complex.exp_sum, Int.cast_sum, sum_mul]

private theorem four_product_sq_le (f : Fin 4 → ℝ) :
    4 * (∏ i, f i) ^ 2 ≤ ∑ i, f i ^ 8 := by
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  rw [Fin.prod_univ_four, Fin.sum_univ_four]
  change 4 * (a * b * c * d) ^ 2 ≤ a ^ 8 + b ^ 8 + c ^ 8 + d ^ 8
  nlinarith only [sq_nonneg ((a*b)^2 - (c*d)^2), sq_nonneg (a^4 - b^4), sq_nonneg (c^4 - d^4)]

private theorem mixed_four_count_le (P : Polynomial ℤ) (B D : Fin 4 → Finset ℕ) (e g : Fin 4 → ℝ)
    (hB : ∀ i, (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P (B i) t‖ ^ 8) ≤ e i)
    (hD : ∀ i, (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P (D i) t‖ ^ 8) ≤ g i) :
    ((((Fintype.piFinset B) ×ˢ (Fintype.piFinset D)).filter
      (fun z => (∑ i, P.eval (z.1 i : ℤ)) = ∑ i, P.eval (z.2 i : ℤ))).card : ℝ) ≤ ((∑ i, e i) + ∑ i, g i) / 8 := by
  classical
  let T := (Fintype.piFinset B) ×ˢ (Fintype.piFinset D)
  let v (p : Fin 4 → ℕ) := ∑ i, P.eval (p i : ℤ)
  let F (t : ℝ) := (∏ i, cubicWeylSum P (B i) t) * conj (∏ i, cubicWeylSum P (D i) t)
  have hId : (∫ t in Set.Icc (0 : ℝ) 1, F t) =
      (((T.filter (fun z => v z.1 = v z.2)).card : ℕ) : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hPoint (t : ℝ) : F t = ∑ z ∈ T, mode (v z.1 - v z.2) t := by
      dsimp only [F]
      rw [product_four_charSum, product_four_charSum]
      unfold charSum
      rw [map_sum, sum_mul_sum, sum_product]
      simp only [v, mode_conj, mode_mul, sub_eq_add_neg]
    simp_rw [hPoint]
    rw [intervalIntegral.integral_finsetSum (fun z _ =>
      (show Continuous (mode (v z.1 - v z.2)) by unfold mode; fun_prop).intervalIntegrable ..)]
    simp_rw [mode_mean, sub_eq_zero]
    rw [← sum_filter]
    simp
  let S (U : Fin 4 → Finset ℕ) (t : ℝ) := ∑ i, ‖cubicWeylSum P (U i) t‖ ^ 8
  have hCont (U : Fin 4 → Finset ℕ) : Continuous (S U) := by
    unfold S cubicWeylSum charSum mode
    fun_prop
  have hInt (U : Fin 4 → Finset ℕ) (v : Fin 4 → ℝ)
      (hU : ∀ i, (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P (U i) t‖ ^ 8) ≤ v i) :
      (∫ t in Set.Icc (0 : ℝ) 1, S U t) ≤ ∑ i, v i := by
    unfold S
    rw [integral_finsetSum _ (fun i _ =>
      (show Continuous (fun t => ‖cubicWeylSum P (U i) t‖ ^ 8) by
        unfold cubicWeylSum charSum mode; fun_prop).integrableOn_Icc)]
    exact sum_le_sum fun i _ => hU i
  have hF : Continuous F := by unfold F cubicWeylSum charSum mode; fun_prop
  have hMaj (t : ℝ) : 8 * ‖F t‖ ≤ S B t + S D t := by
    simp only [F, norm_mul, Complex.norm_conj, norm_prod, S]
    linarith only [four_product_sq_le (fun i => ‖cubicWeylSum P (B i) t‖),
      four_product_sq_le (fun i => ‖cubicWeylSum P (D i) t‖),
      show 2 * (∏ i, ‖cubicWeylSum P (B i) t‖) * (∏ i, ‖cubicWeylSum P (D i) t‖) ≤
        (∏ i, ‖cubicWeylSum P (B i) t‖) ^ 2 + (∏ i, ‖cubicWeylSum P (D i) t‖) ^ 2 by
        nlinarith only [sq_nonneg ((∏ i, ‖cubicWeylSum P (B i) t‖) - ∏ i, ‖cubicWeylSum P (D i) t‖)]]
  have hLe := integral_mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (hF.norm.integrableOn_Icc.const_mul 8) ((hCont B).integrableOn_Icc.add (hCont D).integrableOn_Icc) hMaj
  change (∫ t in Set.Icc (0 : ℝ) 1, 8 * ‖F t‖) ≤ ∫ t in Set.Icc (0 : ℝ) 1, S B t + S D t at hLe
  rw [integral_const_mul, integral_add (hCont B).integrableOn_Icc (hCont D).integrableOn_Icc] at hLe
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) F
  rw [hId, Complex.norm_natCast] at hn
  change ((T.filter (fun z => v z.1 = v z.2)).card : ℝ) ≤ _
  linarith only [hn, hLe, hInt B e hB, hInt D g hD]

/-- Ordered pairs of four label-tuples whose polynomial values can agree modulo q. -/
noncomputable def residueFourPatterns {ι : Type*} (R : Finset ι) (q : ℕ) (w : ι → ZMod q) :
    Finset ((Fin 4 → ι) × (Fin 4 → ι)) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin 4 => R)
  exact (T ×ˢ T).filter (fun z => (∑ i, w (z.1 i)) = ∑ i, w (z.2 i))

/-- Each compatible label pattern contributes at most the arithmetic mean of
its eight local moment bounds, with repeated labels counted repeatedly. -/
theorem cubic_eighth_moment_residue_partition_weighted {ι : Type*} [DecidableEq ι]
    (P : Polynomial ℤ) (A : Finset ℕ) (R : Finset ι) (b : ℕ → ι) (q : ℕ) (w : ι → ZMod q)
    (hb : ∀ x ∈ A, b x ∈ R) (hw : ∀ x ∈ A, ((P.eval (x : ℤ) : ℤ) : ZMod q) = w (b x))
    (E : ι → ℝ) (hE : ∀ r ∈ R, (∫ t in Set.Icc (0 : ℝ) 1,
      ‖cubicWeylSum P (A.filter (fun x => b x = r)) t‖ ^ 8) ≤ E r) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P A t‖ ^ 8) ≤
      ∑ p ∈ residueFourPatterns R q w, ((∑ i, E (p.1 i)) + ∑ i, E (p.2 i)) / 8 := by
  classical
  let T := Fintype.piFinset (fun _ : Fin 4 => A)
  let S := (T ×ˢ T).filter (fun z => (∑ i, P.eval (z.1 i : ℤ)) = ∑ i, P.eval (z.2 i : ℤ))
  let J := residueFourPatterns R q w
  let label (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := (b ∘ z.1, b ∘ z.2)
  let block (r : ι) := A.filter (fun x => b x = r)
  have maps : ∀ z ∈ S, label z ∈ J := by
    intro z hz
    obtain ⟨hT, he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hT
    have loc {v : Fin 4 → ℕ} (hv : v ∈ T) := Fintype.mem_piFinset.mp hv
    have lift {v : Fin 4 → ℕ} (hv : v ∈ T) :
        ((∑ i, P.eval (v i : ℤ) : ℤ) : ZMod q) = ∑ i, w (b (v i)) := by
      push_cast
      exact sum_congr rfl fun i _ => hw _ (loc hv i)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hb _ (loc h₁ i)),
      Fintype.mem_piFinset.mpr (fun i => hb _ (loc h₂ i))⟩, ?_⟩
    exact (lift h₁).symm.trans ((congrArg (fun n : ℤ => (n : ZMod q)) he).trans (lift h₂))
  have fiber : ∀ p ∈ J, ((S.filter (fun z => label z = p)).card : ℝ) ≤
      ((∑ i, E (p.1 i)) + ∑ i, E (p.2 i)) / 8 := by
    intro p hp
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hp).1
    apply le_trans _ (mixed_four_count_le P (block ∘ p.1) (block ∘ p.2) (E ∘ p.1) (E ∘ p.2)
      (fun i => hE _ (Fintype.mem_piFinset.mp hr i)) (fun i => hE _ (Fintype.mem_piFinset.mp hs i)))
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz, hsum⟩ := mem_filter.mp hz
    obtain ⟨hv,hu⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hv i, congrArg (fun k => k.1 i) he⟩,
      Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hu i, congrArg (fun k => k.2 i) he⟩⟩, hsum⟩
  change (∫ t in Set.Icc (0 : ℝ) 1, ‖charSum A (fun x => P.eval (x : ℤ)) t‖ ^ (2 * 4)) ≤ _
  rw [finite_weyl_moment]
  change (S.card : ℝ) ≤ ∑ p ∈ J, _
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  exact sum_le_sum fiber

/-- Every compatible label pattern costs at most the largest single-block eighth moment. -/
theorem cubic_eighth_moment_residue_partition {ι : Type*} [DecidableEq ι]
    (P : Polynomial ℤ) (A : Finset ℕ) (R : Finset ι) (b : ℕ → ι) (q : ℕ) (w : ι → ZMod q)
    (hb : ∀ x ∈ A, b x ∈ R) (hw : ∀ x ∈ A, ((P.eval (x : ℤ) : ℤ) : ZMod q) = w (b x))
    (E : ℝ) (hE : ∀ r ∈ R, (∫ t in Set.Icc (0 : ℝ) 1,
      ‖cubicWeylSum P (A.filter (fun x => b x = r)) t‖ ^ 8) ≤ E) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P A t‖ ^ 8) ≤
      ((residueFourPatterns R q w).card : ℝ) * E := by
  have h := cubic_eighth_moment_residue_partition_weighted P A R b q w hb hw (fun _ => E) hE
  simpa [show (4 * E + 4 * E) / 8 = E by ring] using h

/-- A pointwise test involving only congruences, block sizes and integer difference sets. -/
theorem cubicLargeValues_residue_difference_test {ι : Type*} [DecidableEq ι]
    (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ (R : Finset ι) (b : ℕ → ι)
      (q : ℕ) (w : ι → ZMod q), (∀ x ∈ A, b x ∈ R) →
      (∀ x ∈ A, ((P.eval (x : ℤ) : ℤ) : ZMod q) = w (b x)) →
      let B (r : ι) := A.filter (fun x => b x = r)
      let W (r : ι) := ((supportDifferences ((B r).image (fun x : ℕ => (x : ℤ)))).card : ℝ) *
        ((B r).card : ℝ) ^ 4
      ∀ u : ℝ, 0 ≤ u → u ^ 8 * cubicLargeValues P A u ≤ C * (M : ℝ) ^ η *
        ∑ p ∈ residueFourPatterns R q w, ((∑ i, W (p.1 i)) + ∑ i, W (p.2 i)) / 8 := by
  obtain ⟨C,hC,hBound⟩ := polynomialCollisionCount_four_le_difference P hP η hη
  refine ⟨C,hC,?_⟩
  intro M hM A hA R b q w hb hw B W u hu
  let c := C * (M : ℝ) ^ η
  have hE (r : ι) (_hr : r ∈ R) : (∫ t in Set.Icc (0 : ℝ) 1,
      ‖cubicWeylSum P (B r) t‖ ^ 8) ≤ c * W r := by
    rw [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count]
    simpa only [B,W,c,← mul_assoc] using hBound M hM (B r) ((filter_subset _ _).trans hA)
  apply (cubicLargeValues_le_moment P A 8 hu).trans
  refine (cubic_eighth_moment_residue_partition_weighted P A R b q w hb hw (fun r => c * W r) hE).trans_eq ?_
  change _ = c * _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum, ← mul_sum]
  ring

/-- If all four-term sums of seed values fit in a single interval shorter than q,
reduction modulo q introduces no extra patterns. -/
theorem residueFourPatterns_card_eq_seed_moment (P : Polynomial ℤ) (R : Finset ℕ)
    {q : ℕ} {a H : ℤ} (hq : 4 * H < q) (hR : ∀ r ∈ R, P.eval (r : ℤ) ∈ Icc a (a + H)) :
    ((residueFourPatterns R q (fun r => ((P.eval (r : ℤ) : ℤ) : ZMod q))).card : ℝ) =
      ∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P R t‖ ^ 8 := by
  classical
  let T := Fintype.piFinset (fun _ : Fin 4 => R)
  let wt (v : Fin 4 → ℕ) := ∑ i, P.eval (v i : ℤ)
  have bound {v : Fin 4 → ℕ} (hv : v ∈ T) : 4 * a ≤ wt v ∧ wt v ≤ 4 * (a + H) := by
    constructor
    · simpa [wt] using sum_le_sum (s := (univ : Finset (Fin 4)))
        (fun i _ => (mem_Icc.mp (hR _ (Fintype.mem_piFinset.mp hv i))).1)
    · simpa [wt] using sum_le_sum (s := (univ : Finset (Fin 4)))
        (fun i _ => (mem_Icc.mp (hR _ (Fintype.mem_piFinset.mp hv i))).2)
  change _ = ∫ t in Set.Icc (0 : ℝ) 1, ‖charSum R (fun x => P.eval (x : ℤ)) t‖ ^ (2 * 4)
  rw [finite_weyl_moment]
  suffices h : residueFourPatterns R q (fun r => ((P.eval (r : ℤ) : ℤ) : ZMod q)) =
      (T ×ˢ T).filter (fun z => wt z.1 = wt z.2) by rw [h]
  unfold residueFourPatterns
  apply filter_congr
  intro z hz
  obtain ⟨hv,hw⟩ := mem_product.mp hz
  change (∑ i, ((P.eval (z.1 i : ℤ) : ℤ) : ZMod q)) = (∑ i, ((P.eval (z.2 i : ℤ) : ℤ) : ZMod q)) ↔ _
  rw [← Int.cast_sum, ← Int.cast_sum]
  change ((wt z.1 : ZMod q) = (wt z.2 : ZMod q)) ↔ wt z.1 = wt z.2
  constructor
  · intro he
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hsmall : |wt z.2 - wt z.1| < (q : ℤ) := abs_lt.mpr (by
      have := bound hv
      have := bound hw
      constructor <;> omega)
    have := Int.eq_zero_of_abs_lt_dvd hdiv hsmall
    omega
  · exact congrArg _

private theorem progression_block_moment (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ B ⊆ Icc 1 M, ∀ a q L : ℕ, 0 < L →
      B ⊆ (range L).image (fun j => a + q * j) →
      (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P B t‖ ^ 8) ≤ C * (M : ℝ) ^ η * (L : ℝ) ^ 5 := by
  obtain ⟨C, hC, he⟩ := polynomialCollisionCount_four_le_difference P hP η hη
  refine ⟨3 * C, by positivity, ?_⟩
  intro M hM B hB a q L hL hsub
  let D := supportDifferences (B.image (fun x : ℕ => (x : ℤ)))
  have hD : D ⊆ (Icc (-(L : ℤ)) L).image (fun d => (q : ℤ) * d) := by
    intro d hd
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hd
    have repr {x : ℤ} (hx : x ∈ B.image (fun n : ℕ => (n : ℤ))) :
        ∃ j < L, x = (a : ℤ) + q * j := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hsub hn)
      exact ⟨j, mem_range.mp hj, by norm_cast⟩
    obtain ⟨i, hi, hxi⟩ := repr (mem_product.mp hxy).1
    obtain ⟨j, hj, hyj⟩ := repr (mem_product.mp hxy).2
    refine mem_image.mpr ⟨(i : ℤ) - j, mem_Icc.mpr (by omega), ?_⟩
    change _ = x - y
    change x = _ at hxi
    change y = _ at hyj
    rw [hxi, hyj]
    ring
  have hd : (D.card : ℝ) ≤ 3 * (L : ℝ) := by
    exact_mod_cast ((card_le_card hD).trans card_image_le).trans
      (show (Icc (-(L : ℤ)) L).card ≤ 3 * L by rw [Int.card_Icc]; omega)
  have hb : (B.card : ℝ) ≤ L := by
    exact_mod_cast ((card_le_card hsub).trans card_image_le).trans_eq (card_range L)
  rw [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count]
  calc
    _ ≤ C * (M : ℝ) ^ η * D.card * (B.card : ℝ) ^ 4 := he M hM B hB
    _ ≤ C * (M : ℝ) ^ η * (3 * (L : ℝ)) * (L : ℝ) ^ 4 := by gcongr
    _ = _ := by ring

/-- Each seed r may start its own length-L progression at an independent multiple
of q above r. Only the variation of the seed polynomial values constrains q. -/
theorem cubic_eighth_moment_independently_shifted_blocks (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ R L q : ℕ,
      0 < R → R ≤ M → 0 < L → ∀ a H : ℤ, 4 * H < q →
      (∀ r ∈ Icc 1 R, P.eval (r : ℤ) ∈ Icc a (a + H)) →
      ∀ b o : ℕ → ℕ, (∀ x ∈ A, b x ∈ Icc 1 R ∧ ∃ j < L, x = b x + q * (o (b x) + j)) →
      (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P A t‖ ^ 8) ≤
        C * (M : ℝ) ^ η * ((R : ℝ) * L) ^ 5 := by
  classical
  obtain ⟨C,hC,hBlock⟩ := progression_block_moment P hP.ge (η / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro M hM A hA R L q hR hRM hL a H hq hRange b o hLoc
  let U := Icc 1 R
  let w (r : ℕ) : ZMod q := ((P.eval (r : ℤ) : ℤ) : ZMod q)
  let cost (n : ℕ) := C * (M : ℝ) ^ (η / 2) * (n : ℝ) ^ 5
  have seed : ((residueFourPatterns U q w).card : ℝ) ≤ cost R := by
    rw [residueFourPatterns_card_eq_seed_moment P U hq hRange]
    apply hBlock M hM U (Icc_subset_Icc_right hRM) 1 1 R hR
    intro r hr
    have := mem_Icc.mp hr
    exact mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), by omega⟩
  have hw (x : ℕ) (hx : x ∈ A) : ((P.eval (x : ℤ) : ℤ) : ZMod q) = w (b x) := by
    let f := Int.castRingHom (ZMod q)
    change f (P.eval (x : ℤ)) = f (P.eval (b x : ℤ))
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply]
    apply congrArg (P.eval₂ f)
    change ((x : ℤ) : ZMod q) = ((b x : ℤ) : ZMod q)
    push_cast
    obtain ⟨j, _, he⟩ := (hLoc x hx).2
    exact (congrArg (fun n : ℕ => (n : ZMod q)) he).trans (by simp)
  have each (r : ℕ) (_hr : r ∈ U) : (∫ t in Set.Icc (0 : ℝ) 1,
      ‖cubicWeylSum P (A.filter (fun x => b x = r)) t‖ ^ 8) ≤ cost L := by
    apply hBlock M hM _ ((filter_subset _ _).trans hA) (r + q * o r) q L hL
    intro x hx
    obtain ⟨hx, hr⟩ := mem_filter.mp hx
    obtain ⟨j, hj, he⟩ := (hLoc x hx).2
    exact mem_image.mpr ⟨j, mem_range.mpr hj, by rw [hr, Nat.mul_add] at he; omega⟩
  have hPow : (M : ℝ) ^ (η / 2) * (M : ℝ) ^ (η / 2) = (M : ℝ) ^ η := by
    rw [← Real.rpow_add (by positivity : 0 < (M : ℝ))]
    ring_nf
  calc
    _ ≤ ((residueFourPatterns U q w).card : ℝ) * cost L :=
      cubic_eighth_moment_residue_partition P A U b q w (fun x hx => (hLoc x hx).1) hw _ each
    _ ≤ cost R * cost L := mul_le_mul_of_nonneg_right seed (by dsimp [cost]; positivity)
    _ = _ := by dsimp only [cost]; rw [← hPow]; ring

/-- Fifth-power bounds on the frozen count and on every height for the pure
cube when the shifted blocks have aggregate capacity at most K times the support. -/
theorem cube_shifted_blocks_frozen_and_large_values (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ R L q : ℕ,
      0 < R → R ≤ M → 0 < L → 4 * R ^ 3 < q →
      ∀ b o : ℕ → ℕ, (∀ x ∈ A, b x ∈ Icc 1 R ∧ ∃ j < L, x = b x + q * (o (b x) + j)) →
      ∀ K : ℝ, 0 ≤ K → (R : ℝ) * L ≤ K * A.card →
      let D := C * (M : ℝ) ^ η * K ^ 5 * (A.card : ℝ) ^ 5
      ((frozenCollisions (Polynomial.X ^ 3) A).card : ℝ) ≤ D ∧
        ∀ u : ℝ, 0 ≤ u → u ^ 8 * cubicLargeValues (Polynomial.X ^ 3) A u ≤ D := by
  let P : Polynomial ℤ := Polynomial.X ^ 3
  obtain ⟨C,hC,he⟩ := cubic_eighth_moment_independently_shifted_blocks P (by simp [P]) η hη
  refine ⟨C,hC,?_⟩
  intro M hM A hA R L q hR hRM hL hq b o hLoc K hK hCap D
  have hg := he M hM A hA R L q hR hRM hL 0 ((R : ℤ) ^ 3) (by exact_mod_cast hq)
    (fun r hr => by
      simp only [P, Polynomial.eval_pow, Polynomial.eval_X, zero_add, mem_Icc]
      exact ⟨by positivity, by gcongr; exact_mod_cast (mem_Icc.mp hr).2⟩) b o hLoc
  have hb : (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P A t‖ ^ 8) ≤ D := hg.trans (calc
    _ ≤ C * (M : ℝ) ^ η * (K * A.card) ^ 5 := by gcongr
    _ = _ := by dsimp [D]; ring)
  refine ⟨?_, fun u hu => (cubicLargeValues_le_moment P A 8 hu).trans hb⟩
  rw [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count] at hb
  apply le_trans _ hb
  exact Nat.cast_le.mpr (card_le_card (fun z hz =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩))

/-- Quadratically displaced representatives of an interval of seed labels. -/
def quadraticLiftSupport (R q : ℕ) : Finset ℕ :=
  (Icc 1 R).image (fun r => r + q * r ^ 2)

private theorem quadraticLift_injective (q : ℕ) :
    Function.Injective (fun r : ℕ => r + q * r ^ 2) := by
  apply StrictMono.injective
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij.le _))

/-- On every subset of the lift, distinct ordered pairs off the diagonal give
distinct integer differences. -/
theorem quadraticLift_subset_differences {R q : ℕ} (hq : 2 * R < q) {B : Finset ℕ}
    (hB : B ⊆ quadraticLiftSupport R q) :
    B.card * B.card - B.card ≤ (supportDifferences (B.image (fun x : ℕ => (x : ℤ)))).card := by
  classical
  rw [← offDiag_card]
  let diff (z : ℕ × ℕ) := (z.1 : ℤ) - z.2
  apply card_le_card_of_injOn diff
  · intro z hz
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hz
    exact mem_image.mpr ⟨((z.1 : ℤ), (z.2 : ℤ)), mem_product.mpr
      ⟨mem_image.mpr ⟨z.1, hx, rfl⟩, mem_image.mpr ⟨z.2, hy, rfl⟩⟩, rfl⟩
  · rintro ⟨x,y⟩ hz ⟨u,v⟩ hw he
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hz
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hB hx)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (hB hy)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (hB hu)
    obtain ⟨l, hl, rfl⟩ := mem_image.mp (hB hv)
    dsimp only [diff] at he
    push_cast at he
    have hdvd : (q : ℤ) ∣ ((i : ℤ) - j) - (k - l) := by
      refine ⟨(k : ℤ)^2 - l^2 - (i^2 - j^2), ?_⟩
      linear_combination he
    have hsmall : |((i : ℤ) - j) - (k - l)| < (q : ℤ) := by
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      have := mem_Icc.mp hk
      have := mem_Icc.mp hl
      exact abs_lt.mpr (by constructor <;> omega)
    have hd := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hsmall)
    have hq' : (q : ℤ) ≠ 0 := by omega
    have hs : (i : ℤ)^2 - j^2 = (k : ℤ)^2 - l^2 := by
      apply mul_left_cancel₀ hq'
      linear_combination he - hd
    have hn : (i : ℤ) - j ≠ 0 := by
      intro h
      have hij : i = j := by omega
      exact hne (by rw [hij])
    have hprod : ((i : ℤ) - j) * (i + j) = ((k : ℤ) - l) * (k + l) := by
      linear_combination hs
    rw [← hd] at hprod
    have hsum := mul_left_cancel₀ hn hprod
    have hik : i = k := by omega
    have hjl : j = l := by omega
    simp [hik,hjl]

/-- The lift has maximal off-diagonal difference count on every subset, while
its complete cubic eighth moment is at most the interval seed's eighth moment. -/
theorem cube_quadraticLift_moment_le_interval {R q : ℕ} (hR : 0 < R) (hq : 4 * R ^ 3 < q) :
    let A := quadraticLiftSupport R q
    A.card = R ∧ (∀ B ⊆ A, B.card * B.card - B.card ≤
      (supportDifferences (B.image (fun x : ℕ => (x : ℤ)))).card) ∧
      (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum (Polynomial.X ^ 3) A t‖ ^ 8) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum (Polynomial.X ^ 3) (Icc 1 R) t‖ ^ 8 := by
  classical
  intro A
  let U := Icc 1 R
  let f (r : ℕ) := r + q * r ^ 2
  let b := Function.invFun f
  have hinv (r : ℕ) : b (f r) = r := Function.leftInverse_invFun (quadraticLift_injective q) r
  have hq' : 2 * R < q := by
    have hpow := Nat.pow_le_pow_right hR (show 1 ≤ 3 by decide)
    simp only [pow_one] at hpow
    omega
  refine ⟨?_, fun B hB => quadraticLift_subset_differences hq' hB, ?_⟩
  · simp [A, quadraticLiftSupport, card_image_of_injective _ (quadraticLift_injective q), Nat.card_Icc]
  let P : Polynomial ℤ := Polynomial.X ^ 3
  let w (r : ℕ) : ZMod q := ((P.eval (r : ℤ) : ℤ) : ZMod q)
  have hb (x : ℕ) (hx : x ∈ A) : b x ∈ U := by
    obtain ⟨r,hr,hx⟩ := mem_image.mp hx
    change f r = x at hx
    rw [← hx,hinv]
    exact hr
  have hw (x : ℕ) (hx : x ∈ A) : ((P.eval (x : ℤ) : ℤ) : ZMod q) = w (b x) := by
    obtain ⟨r,_,hx⟩ := mem_image.mp hx
    change f r = x at hx
    rw [← hx,hinv]
    simp [P,w,f]
  have each (r : ℕ) (_hr : r ∈ U) : (∫ t in Set.Icc (0 : ℝ) 1,
      ‖cubicWeylSum P (A.filter (fun x => b x = r)) t‖ ^ 8) ≤ 1 := by
    let B := A.filter (fun x => b x = r)
    have hB : B ⊆ {f r} := by
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      obtain ⟨s,_,hs⟩ := mem_image.mp hx
      change f s = x at hs
      rw [← hs,hinv] at he
      simp [← hs,he]
    have hCard : B.card ≤ 1 := (card_le_card hB).trans_eq (card_singleton _)
    rw [show 8 = 2 * 4 by decide, cubic_even_moment_eq_collision_count]
    change (polynomialCollisionCount P B 4 : ℝ) ≤ 1
    apply Nat.cast_le_one.mpr
    apply card_filter_le .. |>.trans
    simpa using (show B.card ^ 4 * B.card ^ 4 ≤ 1 by
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_left hCard 4) (Nat.pow_le_pow_left hCard 4))
  have h := cubic_eighth_moment_residue_partition P A U b q w hb hw 1 each
  rw [mul_one, residueFourPatterns_card_eq_seed_moment P U (a := 0) (H := (R : ℤ)^3)
    (by exact_mod_cast hq) (fun r hr => by
      simp only [P, Polynomial.eval_pow, Polynomial.eval_X, zero_add, mem_Icc]
      exact ⟨by positivity, by gcongr; exact_mod_cast (mem_Icc.mp hr).2⟩)] at h
  exact h

end GoldbachCubicDifferenceSupport

namespace GoldbachCubicDifferenceSupport

open Finset MeasureTheory WeycherDiagonalMoment GoldbachCubicSelectedPairs Taskdda5bdAux
open scoped ComplexConjugate

private def rowPower {A : Finset ℕ} (v : Fin 4 → ↥A) (k : ℕ) : ℤ :=
  ∑ i, ((v i : ℕ) : ℤ) ^ k

/-- Ordered pairs of rows with identical first, second and third power sums. -/
def cubicSystemCount (A : Finset ℕ) : ℕ :=
  ((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter (fun z =>
    rowPower z.1 1 = rowPower z.2 1 ∧ rowPower z.1 2 = rowPower z.2 2 ∧
    rowPower z.1 3 = rowPower z.2 3)).card

private def rowFactor {A : Finset ℕ} (v : Fin 4 → ↥A) (i : Fin 3) : ℤ :=
  2 * (((v 0 : ℕ) : ℤ) + ((v i.succ : ℕ) : ℤ)) - rowPower v 1

private def rowProduct {A : Finset ℕ} (v : Fin 4 → ↥A) : ℤ :=
  rowFactor v 0 * rowFactor v 1 * rowFactor v 2

private theorem rowProduct_identity {A : Finset ℕ} (v : Fin 4 → ↥A) :
    3 * rowProduct v =
      8 * rowPower v 3 - 6 * rowPower v 1 * rowPower v 2 + (rowPower v 1) ^ 3 := by
  simp [rowProduct, rowFactor, rowPower, Fin.sum_univ_four]
  ring

private theorem rowProduct_bound {A : Finset ℕ} {M : ℕ} (hA : A ⊆ Icc 0 M)
    (v : Fin 4 → ↥A) : (rowProduct v).natAbs ≤ 8 * M ^ 3 := by
  have lim (i : Fin 4) : (v i : ℕ) ≤ M := (mem_Icc.mp (hA (v i).property)).2
  have hb (i : Fin 3) : (rowFactor v i).natAbs ≤ 2 * M := by
    have h0 := lim 0
    have h1 := lim 1
    have h2 := lim 2
    have h3 := lim 3
    fin_cases i <;> simp [rowFactor, rowPower, Fin.sum_univ_four] <;> omega
  change (rowFactor v 0 * rowFactor v 1 * rowFactor v 2).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_mul]
  calc
    _ ≤ (2 * M) * (2 * M) * (2 * M) := Nat.mul_le_mul (Nat.mul_le_mul (hb 0) (hb 1)) (hb 2)
    _ = _ := by ring

private theorem row_regular_fiber {A : Finset ℕ} (x : Fin 4 → ↥A) (hx : rowProduct x ≠ 0) :
    ((univ : Finset (Fin 4 → ↥A)).filter (fun y =>
      rowPower y 1 = rowPower x 1 ∧ rowProduct y = rowProduct x)).card ≤
        (Taskdda5bdAux.sdiv (rowProduct x)).card ^ 2 := by
  classical
  let D := Taskdda5bdAux.sdiv (rowProduct x)
  let f (y : Fin 4 → ↥A) := (rowFactor y 0, rowFactor y 1)
  rw [sq, ← card_product]
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨_,h⟩ := (mem_filter.mp hy).2
    refine mem_product.mpr ⟨Taskdda5bdAux.mem_sdiv hx ?_, Taskdda5bdAux.mem_sdiv hx ?_⟩
    · exact ⟨rowFactor y 1 * rowFactor y 2, by rw [← h]; dsimp [f, rowProduct]; ring⟩
    · exact ⟨rowFactor y 0 * rowFactor y 2, by rw [← h]; dsimp [f, rowProduct]; ring⟩
  · intro y hy z hz he
    obtain ⟨sy,py⟩ := (mem_filter.mp hy).2
    obtain ⟨sz,pz⟩ := (mem_filter.mp hz).2
    have e0 : rowFactor y 0 = rowFactor z 0 := congrArg Prod.fst he
    have e1 : rowFactor y 1 = rowFactor z 1 := congrArg Prod.snd he
    have pn : rowFactor y 0 * rowFactor y 1 ≠ 0 := by
      intro h
      exact hx (py.symm.trans (by simp [rowProduct,h]))
    have e2 : rowFactor y 2 = rowFactor z 2 := by
      apply mul_left_cancel₀ pn
      simpa only [rowProduct, ← e0, ← e1] using py.trans pz.symm
    have es := sy.trans sz.symm
    simp [rowFactor, rowPower, Fin.sum_univ_four] at e0 e1 e2 es
    funext i
    apply Subtype.ext
    have recov : ∀ k : Fin 4, (y k : ℕ) = (z k : ℕ) := by
      intro k
      fin_cases k
      · change (y 0 : ℕ) = (z 0 : ℕ); omega
      · change (y 1 : ℕ) = (z 1 : ℕ); omega
      · change (y 2 : ℕ) = (z 2 : ℕ); omega
      · change (y 3 : ℕ) = (z 3 : ℕ); omega
    exact recov i

private theorem cyclic_row_power {A : Finset ℕ} (v : Fin 4 → ↥A) (i : Fin 3) (k : ℕ) :
    rowPower v k = ((v 0 : ℕ) : ℤ) ^ k + ((v i.succ : ℕ) : ℤ) ^ k +
      ((v (i + 1).succ : ℕ) : ℤ) ^ k + ((v (i + 2).succ : ℕ) : ℤ) ^ k := by
  fin_cases i <;> simp [rowPower, Fin.sum_univ_four] <;> ring

private theorem pair_recovery {a b c d : ℤ} (hs : a + b = c + d)
    (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (ho : a ≤ b ↔ c ≤ d) : a = c ∧ b = d := by
  have hd : d = a + b - c := by omega
  rw [hd] at hq
  have hp : (a - c) * (b - c) = 0 := by nlinarith only [hq]
  rcases mul_eq_zero.mp hp with h | h <;> omega

private theorem row_singular_count (A : Finset ℕ) (i j : Fin 3) :
    ((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter (fun z =>
      rowFactor z.1 i = 0 ∧ rowFactor z.2 j = 0 ∧
      rowPower z.1 1 = rowPower z.2 1 ∧ rowPower z.1 2 = rowPower z.2 2)).card ≤
        2 * A.card ^ 4 := by
  classical
  let entry (v : Fin 4 → ↥A) (k : Fin 4) : ℤ := ((v k : ℕ) : ℤ)
  let f (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) : ↥A × ↥A × ↥A × ↥A × Bool :=
    (z.1 0, z.1 i.succ, z.1 (i+1).succ, z.2 0,
      decide (entry z.2 (j+1).succ ≤ entry z.2 (j+2).succ))
  let T := (univ : Finset (↥A × ↥A × ↥A × ↥A × Bool))
  have ht : T.card = 2 * A.card ^ 4 := by simp [T]; ring
  rw [← ht]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro z hz w hw he
  obtain ⟨az,bz,sz,qz⟩ := (mem_filter.mp hz).2
  obtain ⟨aw,bw,sw,qw⟩ := (mem_filter.mp hw).2
  obtain ⟨h0,h1,h2,h3,ho⟩ : z.1 0 = w.1 0 ∧ z.1 i.succ = w.1 i.succ ∧
      z.1 (i+1).succ = w.1 (i+1).succ ∧ z.2 0 = w.2 0 ∧
      (entry z.2 (j+1).succ ≤ entry z.2 (j+2).succ ↔
       entry w.2 (j+1).succ ≤ entry w.2 (j+2).succ) := by simpa [f] using he
  have extRow (k : Fin 3) (v t : Fin 4 → ↥A) (e0 : v 0 = t 0) (e1 : v k.succ = t k.succ)
      (e2 : v (k+1).succ = t (k+1).succ) (e3 : v (k+2).succ = t (k+2).succ) : v = t := by
    funext l
    have cover : ∀ (k : Fin 3) (l : Fin 4),
      l = 0 ∨ l = k.succ ∨ l = (k+1).succ ∨ l = (k+2).succ := by decide
    rcases cover k l with rfl | rfl | rfl | rfl <;> assumption
  have sl : rowPower z.1 1 = rowPower w.1 1 := by
    unfold rowFactor at az aw
    rw [h0,h1] at az
    omega
  have hl : z.1 = w.1 := by
    apply extRow i _ _ h0 h1 h2
    apply Subtype.ext
    rw [cyclic_row_power z.1 i 1, cyclic_row_power w.1 i 1] at sl
    simp only [pow_one, h0, h1, h2] at sl
    omega
  have sr := sz.symm.trans (sl.trans sw)
  have qr := qz.symm.trans ((congrArg (fun v => rowPower v 2) hl).trans qw)
  have hr : z.2 j.succ = w.2 j.succ := by
    unfold rowFactor at bz bw
    rw [h3,sr] at bz
    apply Subtype.ext
    omega
  rw [cyclic_row_power z.2 j 1, cyclic_row_power w.2 j 1] at sr
  rw [cyclic_row_power z.2 j 2, cyclic_row_power w.2 j 2] at qr
  simp only [pow_one, h3, hr] at sr qr
  obtain ⟨h4,h5⟩ := pair_recovery (a := entry z.2 (j+1).succ) (b := entry z.2 (j+2).succ)
    (c := entry w.2 (j+1).succ) (d := entry w.2 (j+2).succ) (by dsimp [entry]; omega)
    (by dsimp [entry]; linarith only [qr]) ho
  dsimp [entry] at h4 h5
  exact Prod.ext hl (extRow j _ _ h3 hr (Subtype.ext (Int.ofNat_inj.mp h4))
    (Subtype.ext (Int.ofNat_inj.mp h5)))

/-- The first three power sums on an arbitrary support have at most a small
ambient power times the diagonal number of ordered four-against-four solutions. -/
theorem cubicSystemCount_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 0 M,
      (cubicSystemCount A : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C,hC,hBound⟩ := CubicDivisor.uniform 8 η hη
  refine ⟨C + 18, by positivity, ?_⟩
  intro M hM A hA
  let R (x y : Fin 4 → ↥A) := rowProduct x ≠ 0 ∧ rowPower y 1 = rowPower x 1 ∧
    rowProduct y = rowProduct x
  let F (p : Fin 3 × Fin 3) := (univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter
    (fun z => rowFactor z.1 p.1 = 0 ∧ rowFactor z.2 p.2 = 0 ∧
      rowPower z.1 1 = rowPower z.2 1 ∧ rowPower z.1 2 = rowPower z.2 2)
  let G := (univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter (fun z => R z.1 z.2)
  have hg : (G.card : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
    have bound (x : Fin 4 → ↥A) : (((univ : Finset (Fin 4 → ↥A)).filter (R x)).card : ℝ) ≤
        C * (M : ℝ) ^ η := by
      by_cases hx : rowProduct x = 0
      · simp [R,hx, mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      · have hn := row_regular_fiber x hx
        have hd := Taskdda5bdAux.card_sdiv_le (rowProduct x)
        have hb := hBound M hM _ (rowProduct_bound hA x)
        simp only [R,hx,ne_eq,not_false_eq_true,true_and]
        exact (Nat.cast_le.mpr hn).trans ((by exact_mod_cast Nat.pow_le_pow_left hd 2 :
          (((Taskdda5bdAux.sdiv (rowProduct x)).card ^ 2 : ℕ) : ℝ) ≤
          (2 * ((rowProduct x).natAbs.divisors.card : ℝ)) ^ 2).trans hb)
    simpa [G] using CubicDefect.total_bound R _ bound
  have hSing : (univ.biUnion F).card ≤ 18 * A.card ^ 4 := by
    calc
      _ ≤ ∑ p : Fin 3 × Fin 3, (F p).card := card_biUnion_le
      _ ≤ ∑ _p : Fin 3 × Fin 3, 2 * A.card ^ 4 := sum_le_sum fun p _ => row_singular_count A p.1 p.2
      _ = _ := by simp; ring
  have allCount : cubicSystemCount A ≤ G.card + (univ.biUnion F).card := by
    apply le_trans (card_le_card (t := G ∪ univ.biUnion F) ?_) (card_union_le _ _)
    intro z hz
    obtain ⟨e1,e2,e3⟩ := (mem_filter.mp hz).2
    have hprod : rowProduct z.1 = rowProduct z.2 := by
      have h := rowProduct_identity z.1
      rw [e1,e2,e3, ← rowProduct_identity z.2] at h
      omega
    by_cases hx : rowProduct z.1 = 0
    · have vanish (v : Fin 4 → ↥A) (hv : rowProduct v = 0) : ∃ i, rowFactor v i = 0 := by
        simp only [rowProduct, mul_eq_zero] at hv
        rcases hv with (h | h) | h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
      obtain ⟨i,hi⟩ := vanish _ hx
      obtain ⟨j,hj⟩ := vanish _ (hprod.symm.trans hx)
      exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,hj,e1,e2⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx,e1.symm,hprod.symm⟩)
  have hpow : 1 ≤ (M : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hη.le
  calc
    _ ≤ (G.card : ℝ) + (18 * (A.card : ℝ) ^ 4) := by exact_mod_cast allCount.trans (Nat.add_le_add_left hSing _)
    _ ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 + 18 * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
      have h : 18 * (A.card : ℝ) ^ 4 ≤ 18 * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by
        gcongr
        linarith only [hpow]
      linarith only [h,hg]
    _ = _ := by ring

private def powerGap {A : Finset ℕ} (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) (k : ℕ) : ℤ :=
  rowPower z.1 k - rowPower z.2 k

private noncomputable def translationQuad {A : Finset ℕ} (P : Polynomial ℤ)
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) : Polynomial ℤ :=
  Polynomial.C (3 * P.coeff 3 * powerGap z 1) * Polynomial.X ^ 2 +
  Polynomial.C (3 * P.coeff 3 * powerGap z 2 + 2 * P.coeff 2 * powerGap z 1) * Polynomial.X +
  Polynomial.C (P.coeff 3 * powerGap z 3 + P.coeff 2 * powerGap z 2 + P.coeff 1 * powerGap z 1)

private theorem translationQuad_eval {A : Finset ℕ} (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) (s : ℕ) :
    (translationQuad P z).eval (s : ℤ) =
      (∑ i, P.eval (((z.1 i : ℕ) : ℤ) + s)) - ∑ i, P.eval (((z.2 i : ℕ) : ℤ) + s) := by
  simp only [translationQuad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, cubic_eval_expansion P hP, powerGap, rowPower, Fin.sum_univ_four]
  ring

private theorem translationQuad_zero_iff {A : Finset ℕ} (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
    translationQuad P z = 0 ↔ rowPower z.1 1 = rowPower z.2 1 ∧
      rowPower z.1 2 = rowPower z.2 2 ∧ rowPower z.1 3 = rowPower z.2 3 := by
  have ha := CubicDefect.leading_ne_zero P hP
  constructor
  · intro he
    let a := 3 * P.coeff 3 * powerGap z 1
    let b := 3 * P.coeff 3 * powerGap z 2 + 2 * P.coeff 2 * powerGap z 1
    let c := P.coeff 3 * powerGap z 3 + P.coeff 2 * powerGap z 2 + P.coeff 1 * powerGap z 1
    have ev (n : ℤ) : a * n ^ 2 + b * n + c = 0 := by
      have e := congrArg (Polynomial.eval n) he
      simpa only [translationQuad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, a,b,c] using e
    have ec : c = 0 := by simpa using ev 0
    have ea : a = 0 := by linarith only [ev 1, ev (-1), ec]
    have eb : b = 0 := by linarith only [ev 1, ea, ec]
    have h1 : powerGap z 1 = 0 := (mul_eq_zero.mp ea).resolve_left (mul_ne_zero (by decide) ha)
    have h2 : powerGap z 2 = 0 := (mul_eq_zero.mp (by simpa [b,h1] using eb :
      3 * P.coeff 3 * powerGap z 2 = 0)).resolve_left (mul_ne_zero (by decide) ha)
    have h3 : powerGap z 3 = 0 := (mul_eq_zero.mp (by simpa [c,h1,h2] using ec :
      P.coeff 3 * powerGap z 3 = 0)).resolve_left ha
    exact ⟨sub_eq_zero.mp h1,sub_eq_zero.mp h2,sub_eq_zero.mp h3⟩
  · rintro ⟨e1,e2,e3⟩
    simp [translationQuad, powerGap, e1,e2,e3]

private theorem translationQuad_roots {A : Finset ℕ} (P : Polynomial ℤ)
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) (T : Finset ℕ) (hn : translationQuad P z ≠ 0) :
    (T.filter (fun s : ℕ => (translationQuad P z).eval (s : ℤ) = 0)).card ≤ 2 := by
  let Q := translationQuad P z
  let U := T.filter (fun s : ℕ => Q.eval (s : ℤ) = 0)
  have hc : (U.image (fun s : ℕ => (s : ℤ))).card = U.card :=
    card_image_of_injective _ Nat.cast_injective
  change U.card ≤ 2
  rw [← hc]
  apply le_trans (Polynomial.card_le_degree_of_subset_roots (p := Q) ?_)
  · dsimp [Q, translationQuad]
    compute_degree
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (Polynomial.mem_roots hn).mpr (mem_filter.mp hs).2

/-- Counts only collisions created at the indicated translation. -/
noncomputable def transientCubicCount (P : Polynomial ℤ) (A : Finset ℕ) (s : ℕ) : ℕ := by
  classical
  exact ((univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter (fun z =>
    translationQuad P z ≠ 0 ∧ (translationQuad P z).eval (s : ℤ) = 0)).card

/-- A nonpersistent ordered pair contributes at most two translations. -/
theorem transientCubicCount_sum_le (P : Polynomial ℤ) (A T : Finset ℕ) :
    ∑ s ∈ T, transientCubicCount P A s ≤ 2 * A.card ^ 8 := by
  classical
  let allRows := (univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)))
  let hit (s : ℕ) (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :=
    translationQuad P z ≠ 0 ∧ (translationQuad P z).eval (s : ℤ) = 0
  have count : ∑ s ∈ T, transientCubicCount P A s = ∑ z ∈ allRows, (T.filter (fun s => hit s z)).card := by
    simp only [transientCubicCount, card_eq_sum_ones, sum_filter, hit, allRows]
    rw [sum_comm]
  rw [count]
  calc
    _ ≤ ∑ _z ∈ allRows, 2 := by
      apply sum_le_sum
      intro z _
      by_cases hz : translationQuad P z = 0
      · simp [hit,hz]
      · simpa [hit,hz] using translationQuad_roots P z T hz
    _ = _ := by simp [allRows]; ring

/-- At a single translate the full moment splits exactly into the cubic system
count and the nonpersistent collisions at that translate. -/
theorem cubic_eighth_moment_translate_eq (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (s : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P (A.image (fun x => x + s)) t‖ ^ 8) =
      (cubicSystemCount A : ℝ) + transientCubicCount P A s := by
  classical
  let f (x : ↥A) : ℤ := P.eval (((x : ℕ) : ℤ) + s)
  have hsum (t : ℝ) : cubicWeylSum P (A.image (fun x => x + s)) t = charSum univ f t := by
    unfold cubicWeylSum charSum
    rw [sum_image (fun x _ y _ he => Nat.add_right_cancel he)]
    simp only [Nat.cast_add, f]
    rw [← sum_attach A (fun x : ℕ => mode (P.eval ((x : ℤ) + s)) t)]
    rfl
  simp_rw [hsum]
  change (∫ t in Set.Icc (0 : ℝ) 1, ‖charSum univ f t‖ ^ (2 * 4)) = _
  rw [finite_weyl_moment]
  simp only [Fintype.piFinset_univ, univ_product_univ]
  let U := (univ : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A))).filter (fun z =>
    (∑ i, f (z.1 i)) = ∑ i, f (z.2 i))
  have split := card_filter_add_card_filter_not (s := U) (fun z => translationQuad P z = 0)
  have persistent : (U.filter (fun z => translationQuad P z = 0)).card = cubicSystemCount A := by
    apply congrArg card
    ext z
    simp only [U, mem_filter, mem_univ, true_and, translationQuad_zero_iff P hP]
    constructor
    · exact And.right
    · intro he
      have hn := (translationQuad_zero_iff P hP z).mpr he
      exact ⟨sub_eq_zero.mp (by rw [← translationQuad_eval P hP, hn]; simp),he⟩
  have transient : (U.filter (fun z => translationQuad P z ≠ 0)).card = transientCubicCount P A s := by
    apply congrArg card
    ext z
    simp only [U, mem_filter, mem_univ, true_and, translationQuad_eval P hP, sub_eq_zero, f]
    tauto
  change (U.card : ℝ) = _
  exact_mod_cast (split.symm.trans (congrArg₂ (· + ·) persistent transient))

/-- Simultaneous exceptional set for every height, for an arbitrary fixed
shape and a finite set of translates. The ambient loss uses the shape's width. -/
theorem cubicLargeValues_exceptional_translates (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 2 ≤ R → ∀ A ⊆ Icc 0 R, A.Nonempty →
      ∀ (T : Finset ℕ) (K : ℝ), 0 < K → ∃ E ⊆ T, K * (E.card : ℝ) ≤ 2 * (A.card : ℝ) ^ 3 ∧
      ∀ s ∈ T \ E, ∀ u : ℝ, 0 ≤ u →
        u ^ 8 * cubicLargeValues P (A.image (fun x => x + s)) u ≤
          C * (R : ℝ) ^ η * (A.card : ℝ) ^ 4 + K * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C,hC,hBound⟩ := cubicSystemCount_le η hη
  refine ⟨C,hC,?_⟩
  intro R hR A hA hNon T K _
  let E := T.filter (fun s => K * (A.card : ℝ) ^ 5 < transientCubicCount P A s)
  refine ⟨E,filter_subset _ _,?_,?_⟩
  · have pos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hNon)
    apply le_of_mul_le_mul_right _ (pow_pos pos 5)
    calc
      _ = ∑ _s ∈ E, K * (A.card : ℝ) ^ 5 := by simp; ring
      _ ≤ ∑ s ∈ E, (transientCubicCount P A s : ℝ) :=
        sum_le_sum fun s hs => (mem_filter.mp hs).2.le
      _ ≤ (2 * (A.card : ℝ) ^ 8) := by exact_mod_cast transientCubicCount_sum_le P A E
      _ = _ := by ring
  · intro s hs u hu
    obtain ⟨hsT,hsE⟩ := mem_sdiff.mp hs
    have hb : (transientCubicCount P A s : ℝ) ≤ K * (A.card : ℝ) ^ 5 :=
      le_of_not_gt fun h => hsE (mem_filter.mpr ⟨hsT,h⟩)
    have hm := cubic_eighth_moment_translate_eq P hP A s
    exact (cubicLargeValues_le_moment P _ 8 hu).trans
      (hm.le.trans (add_le_add (hBound R hR A hA) hb))

private theorem powerGap_abs {A : Finset ℕ} {R : ℕ} (hA : A ⊆ Icc 0 R)
    (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) (k : ℕ) : |powerGap z k| ≤ 4 * (R : ℤ) ^ k := by
  have hr (v : Fin 4 → ↥A) : rowPower v k ∈ Icc 0 (4 * (R : ℤ) ^ k) := by
    apply mem_Icc.mpr
    refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
    calc
      _ ≤ ∑ _i : Fin 4, (R : ℤ) ^ k := sum_le_sum fun i _ =>
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp (hA (v i).property)).2) _
      _ = _ := by simp
  have hv := mem_Icc.mp (hr z.1)
  have hw := mem_Icc.mp (hr z.2)
  unfold powerGap
  exact abs_le.mpr (by constructor <;> omega)

/-- Beyond both lower-coefficient bounds an integer translation can only
preserve the full system, even for a sparse shape of large difference set. -/
theorem cubic_eighth_moment_far_translate (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {A : Finset ℕ} {R s : ℕ} (hA : A ⊆ Icc 0 R)
    (hVal : |P.coeff 3| * (4 * (R : ℤ) ^ 3) + |P.coeff 2| * (4 * (R : ℤ) ^ 2) +
      |P.coeff 1| * (4 * (R : ℤ)) < s)
    (hDer : 3 * |P.coeff 3| * (4 * (R : ℤ) ^ 2) + 2 * |P.coeff 2| * (4 * (R : ℤ)) < s) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖cubicWeylSum P (A.image (fun x => x + s)) t‖ ^ 8) =
      (cubicSystemCount A : ℝ) := by
  rw [cubic_eighth_moment_translate_eq P hP]
  suffices transientCubicCount P A s = 0 by simp [this]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hn,he⟩ := (mem_filter.mp hz).2
  let a := 3 * P.coeff 3 * powerGap z 1
  let b := 3 * P.coeff 3 * powerGap z 2 + 2 * P.coeff 2 * powerGap z 1
  let c := P.coeff 3 * powerGap z 3 + P.coeff 2 * powerGap z 2 + P.coeff 1 * powerGap z 1
  have eqn : a * (s : ℤ) ^ 2 + b * s + c = 0 := by
    simpa only [translationQuad, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, a,b,c] using he
  have hc : |c| < (s : ℤ) := by
    apply lt_of_le_of_lt _ hVal
    calc
      _ ≤ (|P.coeff 3| * |powerGap z 3| + |P.coeff 2| * |powerGap z 2|) +
          |P.coeff 1| * |powerGap z 1| := by
        dsimp [c]
        grw [abs_add_le, abs_add_le]
        simp [abs_mul]
      _ ≤ _ := by gcongr <;> first | exact powerGap_abs hA z _ | simpa only [pow_one] using powerGap_abs hA z 1
  have hb : |b| < (s : ℤ) := by
    apply lt_of_le_of_lt _ hDer
    calc
      _ ≤ 3 * |P.coeff 3| * |powerGap z 2| + 2 * |P.coeff 2| * |powerGap z 1| := by
        dsimp [b]
        grw [abs_add_le]
        norm_num [abs_mul]
      _ ≤ _ := by gcongr <;> first | exact powerGap_abs hA z _ | simpa only [pow_one] using powerGap_abs hA z 1
  have hc0 : c = 0 := Int.eq_zero_of_abs_lt_dvd ⟨- (a * s + b), by linarith only [eqn]⟩ hc
  have hs : (s : ℤ) ≠ 0 := ne_of_gt ((abs_nonneg _).trans_lt hc)
  have ev : (a * s + b) * (s : ℤ) = 0 := by linarith only [eqn,hc0]
  have ev' := (mul_eq_zero.mp ev).resolve_right hs
  have hb0 : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-a, by linarith only [ev']⟩ hb
  have ha0 : a = 0 := (mul_eq_zero.mp (show a * (s : ℤ) = 0 by linarith only [ev',hb0])).resolve_right hs
  apply hn
  change Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c = 0
  simp [ha0,hb0,hc0]

private theorem localized_cauchy_count {α : Type*} [DecidableEq α]
    (U : Finset α) (w g : α → ℤ) (D : ℕ)
    (hD : ∀ v ∈ U.image w, ((U.filter (fun x => w x = v)).image g).card ≤ D) :
    ((U ×ˢ U).filter (fun p => w p.1 = w p.2)).card ≤
      D * ((U ×ˢ U).filter (fun p => w p.1 = w p.2 ∧ g p.1 = g p.2)).card := by
  classical
  let V := U.image w
  let H := U.image g
  have e₁ := pair_card U w V (fun x hx => mem_image_of_mem _ hx)
  have e₂ := pair_card U (fun x => (w x, g x)) (V ×ˢ H)
    (fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩)
  simp only [Prod.mk.injEq] at e₂
  rw [e₁, e₂, sum_product, mul_sum]
  apply sum_le_sum
  intro v hv
  let S := U.filter (fun x => w x = v)
  let G := S.image g
  have hmap (x) (hx : x ∈ S) : g x ∈ G := mem_image_of_mem _ hx
  have hsplit := card_eq_sum_card_fiberwise (f := g) (s := S) (t := G) hmap
  change S.card ^ 2 ≤ _
  rw [hsplit]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul (hD v hv) ?_)
  have hsub : G ⊆ H := image_subset_image (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq ?_
  apply sum_congr rfl
  intro h _
  simp only [S, filter_filter, Prod.mk.injEq]

private def nonzeroGaps (P : Polynomial ℤ) (A : Finset ℕ) :=
  (univ : Finset (↥A × ↥A)).filter (fun p => pairWeightDifference P p ≠ 0)

private def harmonicFreq (P : Polynomial ℤ) {A : Finset ℕ} (b : ℕ × (↥A × ↥A)) : ℤ :=
  b.1 * pairWeightDifference P b.2

private theorem harmonic_energy_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ K : ℕ, K ≤ M →
      let U := Icc 1 K ×ˢ nonzeroGaps P A
      (((U ×ˢ U).filter (fun p => harmonicFreq P p.1 = harmonicFreq P p.2)).card : ℝ) ≤
        C * (M : ℝ) ^ η * K * (A.card : ℝ) ^ 2 := by
  classical
  obtain ⟨B,hB,hdiv⟩ := uniform (2 * (lsum P).natAbs) 4 (η/2) (by positivity)
  obtain ⟨C,hC,hen⟩ := pairWeightEnergy_le P hP.ge (η/2) (by positivity)
  refine ⟨B*C, by positivity, ?_⟩
  intro M hM A hA K hK U
  let D := ⌊B * (M : ℝ) ^ (η/2)⌋₊
  have hf (y : ↥A) : |P.eval ((y : ℕ) : ℤ)| ≤ lsum P * (M : ℤ)^3 := by
    simpa only [hP] using abs_eval_le P M (by omega) (y : ℕ)
      (by exact_mod_cast mem_Icc.mp (hA y.property))
  have hloc (v) (hv : v ∈ U.image (harmonicFreq P)) :
      ((U.filter (fun x => harmonicFreq P x = v)).image (fun x => (x.1 : ℤ))).card ≤ D := by
    obtain ⟨⟨k,p⟩,hk,rfl⟩ := mem_image.mp hv
    obtain ⟨hk, hp⟩ := mem_product.mp hk
    have hk' := mem_Icc.mp hk
    have hn : harmonicFreq P (k,p) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)) (mem_filter.mp hp).2
    have sub : (U.filter (fun x => harmonicFreq P x = harmonicFreq P (k,p))).image
        (fun x => (x.1 : ℤ)) ⊆ sdiv (harmonicFreq P (k,p)) := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact mem_sdiv hn ⟨_,(mem_filter.mp hx).2.symm⟩
    refine (card_le_card sub).trans (Nat.le_floor ?_)
    apply hdiv M (by omega)
    have hkM : (k : ℤ) ≤ M := by exact_mod_cast (hk'.2.trans hK)
    have hab := (abs_sub (P.eval ((p.2 : ℕ) : ℤ)) (P.eval ((p.1 : ℕ) : ℤ))).trans
      (add_le_add (hf p.2) (hf p.1))
    have hmag : |harmonicFreq P (k,p)| ≤ 2 * |lsum P| * (M : ℤ)^4 := by
      rw [harmonicFreq, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      calc
        _ ≤ (M : ℤ) * (lsum P * (M : ℤ)^3 + lsum P * (M : ℤ)^3) :=
          mul_le_mul hkM hab (abs_nonneg _) (Int.natCast_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (lsum P))) (pow_nonneg (Int.natCast_nonneg M) 4)]
    exact_mod_cast (by simpa only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_pow,
      Int.natCast_natAbs] using hmag :
        ((harmonicFreq P (k,p)).natAbs : ℤ) ≤ ((2 * (lsum P).natAbs * M ^ 4 : ℕ) : ℤ))
  have hdiag : ((U ×ˢ U).filter (fun p => harmonicFreq P p.1 = harmonicFreq P p.2 ∧
      (p.1.1 : ℤ) = p.2.1)).card ≤ K * pairWeightEnergy P A := by
    let E := (univ : Finset ((↥A × ↥A) × (↥A × ↥A))).filter
      (fun z => pairWeightDifference P z.1 = pairWeightDifference P z.2)
    have hc : (Icc 1 K ×ˢ E).card = K * pairWeightEnergy P A := by simp [E,pairWeightEnergy]
    rw [← hc]
    apply card_le_card_of_injOn (fun p => (p.1.1,p.1.2,p.2.2))
    · rintro ⟨⟨k,x⟩,⟨l,y⟩⟩ hz
      obtain ⟨hp,hw,he⟩ := mem_filter.mp hz
      have hk := (mem_product.mp (mem_product.mp hp).1).1
      have he' : k = l := by exact_mod_cast he
      subst l
      have hk' : 1 ≤ k := (mem_Icc.mp hk).1
      exact mem_product.mpr ⟨hk,mem_filter.mpr ⟨mem_univ _, mul_left_cancel₀
        (by exact_mod_cast (show k ≠ 0 by omega) : (k : ℤ) ≠ 0) hw⟩⟩
    · rintro ⟨⟨k,x⟩,⟨l,y⟩⟩ hz ⟨⟨k',x'⟩,⟨l',y'⟩⟩ hz' he
      have h₁ : (k : ℤ) = l := (mem_filter.mp hz).2.2
      have h₂ : (k' : ℤ) = l' := (mem_filter.mp hz').2.2
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨⟨he.1,he.2.1⟩,by omega,he.2.2⟩
  have hr := (localized_cauchy_count U (harmonicFreq P) (fun x => (x.1 : ℤ)) D hloc).trans
    (Nat.mul_le_mul_left D hdiag)
  have hd : (D : ℝ) ≤ B * (M : ℝ) ^ (η/2) := Nat.floor_le (by positivity)
  calc
    _ ≤ (D : ℝ) * (K * (pairWeightEnergy P A : ℝ)) := by exact_mod_cast hr
    _ ≤ (B * (M : ℝ) ^ (η/2)) * (K * (C * (M : ℝ) ^ (η/2) * (A.card : ℝ)^2)) := by
      gcongr
      exact hen M hM A hA
    _ = _ := by
      rw [show (M : ℝ)^η = (M : ℝ)^(η/2) * (M : ℝ)^(η/2) by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]; ring_nf]
      ring

private theorem norm_mode_one (d : ℤ) (t : ℝ) : ‖mode d t‖ = 1 := by
  simp [mode,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem unit_power_deficit (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    1 - (z ^ k).re ≤ (k : ℝ)^2 * (1 - z.re) := by
  have lip (n : ℕ) : ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z ^ (n+1) - 1 = z * (z^n - 1) + (z - 1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,hz,one_mul,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add ih le_rfl
  have dist (v : ℂ) (hv : ‖v‖ = 1) : ‖v-1‖^2 = 2*(1-v.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hv]
    simp
    ring
  have h := pow_le_pow_left₀ (norm_nonneg _) (lip k) 2
  rw [dist _ (by simp [norm_pow,hz]), mul_pow,dist z hz] at h
  linarith

private theorem gap_power_sum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    (∑ p : ↥A × ↥A, (mode (pairWeightDifference P p) t).re) = ‖cubicWeylSum P A t‖^2 := by
  let f (x : ↥A) := P.eval ((x : ℕ) : ℤ)
  have hsum : cubicWeylSum P A t = ∑ x : ↥A, mode (f x) t :=
    (sum_finset_coe (fun x : ℕ => mode (P.eval (x : ℤ)) t) A).symm
  have hpair : (∑ p : ↥A × ↥A, mode (pairWeightDifference P p) t) =
      ((‖cubicWeylSum P A t‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,hsum,
      map_sum,sum_mul_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [mode_conj,mode_mul]
    congr 1
    dsimp [pairWeightDifference,f]
    ring
  simpa only [Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re hpair

private theorem harmonic_deficit (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) (k : ℕ) :
    ∑ p ∈ nonzeroGaps P A, (1 - (mode (harmonicFreq P (k,p)) t).re) ≤
      (k : ℝ)^2 * ((A.card : ℝ)^2 - ‖cubicWeylSum P A t‖^2) := by
  have hpow (d : ℤ) : mode ((k : ℤ)*d) t = (mode d t)^k := by
    unfold mode
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hs := gap_power_sum P A t
  calc
    _ ≤ ∑ p ∈ nonzeroGaps P A, (k : ℝ)^2 * (1 - (mode (pairWeightDifference P p) t).re) := by
      apply sum_le_sum
      intro p _
      exact (hpow _ ▸ unit_power_deficit (mode (pairWeightDifference P p) t) (norm_mode_one _ _) k)
    _ ≤ ∑ p : ↥A × ↥A, (k : ℝ)^2 * (1 - (mode (pairWeightDifference P p) t).re) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro p _ _
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((le_abs_self _).trans
        ((Complex.abs_re_le_norm _).trans_eq (norm_mode_one _ _))))
    _ = _ := by rw [← mul_sum,sum_sub_distrib,hs]; simp [sq]

private theorem zero_gap_card (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℕ) :
    A.card^2 ≤ (nonzeroGaps P A).card + 3*A.card := by
  classical
  let Z := (univ : Finset (↥A × ↥A)).filter (fun p => pairWeightDifference P p = 0)
  have hZ : Z.card ≤ 3 * (univ : Finset ↥A).card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _)
    intro x _
    let B := A.image (fun n : ℕ => (n : ℤ))
    refine le_trans ?_ ((card_level_le B P (by omega) (P.eval ((x : ℕ) : ℤ))).trans_eq hP)
    apply card_le_card_of_injOn (fun p : ↥A × ↥A => ((p.2 : ℕ) : ℤ))
    · rintro ⟨y,z⟩ hp
      obtain ⟨hp,hx⟩ := mem_filter.mp hp
      change y = x at hx
      subst y
      exact mem_filter.mpr ⟨mem_image_of_mem _ z.property,sub_eq_zero.mp (mem_filter.mp hp).2⟩
    · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
      have ha : a = x := (mem_filter.mp h₁).2
      have hc : c = x := (mem_filter.mp h₂).2
      change ((b : ℕ) : ℤ) = ((d : ℕ) : ℤ) at he
      exact Prod.ext (ha.trans hc.symm) (Subtype.ext (Int.ofNat_inj.mp he))
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (↥A × ↥A)))
    (fun p => pairWeightDifference P p = 0)
  change Z.card + (nonzeroGaps P A).card = _ at hs
  simp only [card_univ,Fintype.card_prod,Fintype.card_coe] at hs hZ
  rw [sq,← hs]
  omega

private theorem harmonic_peak_lower (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (hA : 12 ≤ A.card) (K : ℕ) (t u : ℝ)
    (hu : 0 ≤ u) (ht : u ≤ ‖cubicWeylSum P A t‖)
    (hδ : (K : ℝ)^2 * ((A.card : ℝ)^2-u^2) ≤ (A.card : ℝ)^2/4) :
    (K : ℝ) * (A.card : ℝ)^2 / 2 ≤
      ‖charSum (Icc 1 K ×ˢ nonzeroGaps P A) (harmonicFreq P) t‖ := by
  have hN : (12 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hcard : (A.card : ℝ)^2 ≤ (nonzeroGaps P A).card + 3*(A.card : ℝ) := by
    exact_mod_cast zero_gap_card P hP A
  have hsq := pow_le_pow_left₀ hu ht 2
  have hnon := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (cubicWeylSum_norm_le P A t) 2)
  have hbound (k : ℕ) (hk : k ∈ Icc 1 K) :
      (A.card : ℝ)^2 / 2 ≤ ∑ p ∈ nonzeroGaps P A, (mode (harmonicFreq P (k,p)) t).re := by
    have h := harmonic_deficit P A t k
    rw [sum_sub_distrib] at h
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hk).2
    have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) hkK 2)
      (sub_le_sub_left hsq ((A.card : ℝ)^2)) hnon (sq_nonneg (K : ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) A.card)]
  apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  unfold charSum
  rw [sum_product]
  simp only [Complex.re_sum]
  convert sum_le_sum hbound using 1
  simp
  ring

/-- At an upper level the deficit controls how many integer harmonics can be
tested simultaneously. The interval and the support enter only through the
divisor estimate and the fourth moment of the original sum. -/
theorem cubicLargeValues_harmonic_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, 12 ≤ A.card →
      ∀ K : ℕ, 0 < K → K ≤ M → ∀ u : ℝ, 0 ≤ u →
      (K : ℝ)^2 * ((A.card : ℝ)^2 - u^2) ≤ (A.card : ℝ)^2/4 →
      K * (A.card : ℝ)^2 * cubicLargeValues P A u ≤ C * (M : ℝ)^η := by
  classical
  obtain ⟨B,hB,henergy⟩ := harmonic_energy_le P hP η hη
  refine ⟨4*B,by positivity,?_⟩
  intro M hM A hA hN K hK hKM u hu hδ
  let U := Icc 1 K ×ˢ nonzeroGaps P A
  let F := charSum U (harmonicFreq P)
  let E := {t | u ≤ ‖cubicWeylSum P A t‖}
  let L := (K : ℝ)*(A.card : ℝ)^2/2
  have hE : MeasurableSet E := (isClosed_le continuous_const (continuous_cubicWeylSum P A).norm).measurableSet
  have hF : Continuous F := by unfold F charSum mode; fun_prop
  have hmoment : L^2 * cubicLargeValues P A u ≤ B * (M : ℝ)^η * K * (A.card : ℝ)^2 := by
    calc
      _ = ∫ t, E.indicator (fun _ : ℝ => L^2) t ∂unitFrequencyMeasure := by
        rw [integral_indicator_const _ hE]
        exact mul_comm _ _
      _ ≤ ∫ t, ‖F t‖^2 ∂unitFrequencyMeasure := by
        apply integral_mono ((integrable_const _).indicator hE) (hF.norm.pow 2).integrableOn_Icc
        intro t
        by_cases ht : t ∈ E
        · rw [Set.indicator_of_mem ht]
          exact pow_le_pow_left₀ (by positivity : 0 ≤ (K : ℝ)*(A.card : ℝ)^2/2)
            (harmonic_peak_lower P hP A hN K t u hu ht hδ) 2
        · rw [Set.indicator_of_notMem ht]
          exact sq_nonneg _
      _ = (((U ×ˢ U).filter (fun p => harmonicFreq P p.1 = harmonicFreq P p.2)).card : ℝ) := by
        change (∫ t in Set.Icc (0 : ℝ) 1, ‖F t‖^2) = _
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact collision_energy _ _
      _ ≤ _ := henergy M hM A hA K hKM
  have hp : 0 < (K : ℝ)*(A.card : ℝ)^2 := by
    have : 0 < A.card := by omega
    positivity
  apply le_of_mul_le_mul_right _ hp
  dsimp only [L] at hmoment
  linarith only [hmoment]

/-- Every support obeys the required weak eighth-moment estimate throughout
the upper band, with an ambient power of slack in the squared height. -/
theorem cubicLargeValues_top_band (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ u : ℝ, 0 ≤ u →
      16 * ((A.card : ℝ)^2 - u^2) ≤ (M : ℝ)^(ε/2) →
      u^8 * cubicLargeValues P A u ≤ C * (M : ℝ)^(ε/2) * (A.card : ℝ)^5 := by
  classical
  obtain ⟨C,hC,harm⟩ := cubicLargeValues_harmonic_bound P hP (ε/4) (by positivity)
  obtain ⟨B,hB,hfour⟩ := pairWeightEnergy_le P hP.ge (ε/4) (by positivity)
  refine ⟨max C (12*B),by positivity,?_⟩
  intro M hM A hA u hu htop
  let N : ℝ := A.card
  let X := (M : ℝ)^(ε/4)
  have hx : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by positivity)
  have hxpos : 0 < X := by linarith
  have he : (M : ℝ)^(ε/2) = X*X := by
    dsimp [X]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
    congr 1
    ring
  rw [he] at htop ⊢
  have hnon : 0 ≤ cubicLargeValues P A u := ENNReal.toReal_nonneg
  by_cases hun : u ≤ N
  case neg =>
    have hzero : {t | u ≤ ‖cubicWeylSum P A t‖} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun t ht => hun (ht.trans (cubicWeylSum_norm_le P A t)))
    simp [cubicLargeValues,hzero]
    positivity
  have hn : 0 ≤ N := by dsimp [N]; positivity
  change u^8 * cubicLargeValues P A u ≤ max C (12*B) * (X*X) * N^5
  by_cases hsmall : N ≤ 12*X
  · have h4 := ((cubicLargeValues_le_moment P A 4 hu).trans (cubic_fourth_moment_le P A)).trans
      (hfour M hM A hA)
    calc
      _ = u^4 * (u^4 * cubicLargeValues P A u) := by ring
      _ ≤ N^4 * (B*X*N^2) :=
        mul_le_mul (pow_le_pow_left₀ hu hun 4) h4 (by positivity) (by positivity)
      _ = N * (B*X*N^5) := by ring
      _ ≤ (12*X) * (B*X*N^5) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ _ := by
        calc
          _ = (12*B) * (X*X) * N^5 := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
  have hNX : 1 ≤ N/X := (le_div_iff₀ hxpos).mpr (by linarith)
  let K := ⌈N/X⌉₊
  have hkpos : 0 < K := Nat.one_le_ceil_iff.mpr (by linarith)
  have hNnum : 12 ≤ A.card := by
    have : (12 : ℝ) ≤ A.card := by change 12 ≤ N; linarith
    exact_mod_cast this
  have hKS : K ≤ A.card := Nat.ceil_le.mpr (div_le_self hn hx)
  have hKM : K ≤ M := hKS.trans (by simpa using card_le_card hA)
  have hk₁ : N ≤ K*X := (div_le_iff₀ hxpos).mp (Nat.le_ceil _)
  have hk₂ : (K : ℝ)*X ≤ 2*N := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N/X by positivity)
    have : (K : ℝ) ≤ 2*(N/X) := by dsimp only [K]; linarith
    simpa [div_mul_cancel₀ _ hxpos.ne',mul_assoc] using mul_le_mul_of_nonneg_right this hxpos.le
  have hd : (K : ℝ)^2 * (N^2-u^2) ≤ N^2/4 := by
    have h₁ := mul_le_mul_of_nonneg_left htop (sq_nonneg (K : ℝ))
    have h₂ := pow_le_pow_left₀ (by positivity) hk₂ 2
    change 16*(N^2-u^2) ≤ X*X at htop
    change (K : ℝ)^2 * (16*(N^2-u^2)) ≤ _ at h₁
    linarith only [h₁,h₂]
  have hb := harm M hM A hA hNnum K hkpos hKM u hu hd
  change (K : ℝ)*N^2*cubicLargeValues P A u ≤ C*X at hb
  calc
    _ ≤ N^8 * cubicLargeValues P A u := by gcongr
    _ = N * (N^2*cubicLargeValues P A u) * N^5 := by ring
    _ ≤ (K*X) * (N^2*cubicLargeValues P A u) * N^5 := by gcongr
    _ = ((K : ℝ)*N^2*cubicLargeValues P A u) * X * N^5 := by ring
    _ ≤ (C*X) * X * N^5 := by gcongr
    _ ≤ _ := by rw [mul_assoc C X X]; gcongr; exact le_max_left _ _

/-- Sum of the squared Weyl sums at the first |A| harmonics, with the
equal-polynomial-value pairs removed at each harmonic. -/
noncomputable def cubicHarmonicExcess (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 A.card, (‖cubicWeylSum P A ((k : ℝ)*t)‖^2 -
    ((univ : Finset (↥A × ↥A)).filter (fun p => pairWeightDifference P p = 0)).card)

private theorem cubicHarmonicExcess_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    cubicHarmonicExcess P A t =
      (charSum (Icc 1 A.card ×ˢ nonzeroGaps P A) (harmonicFreq P) t).re := by
  classical
  unfold cubicHarmonicExcess charSum
  rw [sum_product,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [← gap_power_sum,Complex.re_sum]
  let g := pairWeightDifference (A := A) P
  let f (p : ↥A × ↥A) := (mode (g p) ((k : ℝ)*t)).re
  let Z := (univ : Finset (↥A × ↥A)).filter (fun p => g p = 0)
  have hZ : ∑ p ∈ Z, f p = (Z.card : ℝ) := by
    calc
      _ = ∑ _p ∈ Z, (1 : ℝ) := sum_congr rfl fun p hp => by
        simp [f,(mem_filter.mp hp).2,mode]
      _ = _ := by simp
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (↥A × ↥A)) (fun p => g p = 0) f
  have hsum : ∑ p ∈ nonzeroGaps P A, f p = ∑ p, f p - (Z.card : ℝ) := by
    change (∑ p ∈ Z, f p) + (∑ p ∈ nonzeroGaps P A, f p) = _ at hsplit
    rw [hZ] at hsplit
    linarith
  change ∑ p, f p - (Z.card : ℝ) = _
  rw [← hsum]
  apply sum_congr rfl
  intro p _
  dsimp [f,mode,harmonicFreq,g]
  push_cast
  ring_nf

theorem cubicHarmonicExcess_second_moment (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (∫ t, (cubicHarmonicExcess P A t)^2 ∂unitFrequencyMeasure) ≤
        C * (M : ℝ)^η * (A.card : ℝ)^3 := by
  classical
  obtain ⟨C,hC,hbound⟩ := harmonic_energy_le P hP η hη
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  let U := Icc 1 A.card ×ˢ nonzeroGaps P A
  let F := charSum U (harmonicFreq P)
  have hc : Continuous F := by unfold F charSum mode; fun_prop
  simp_rw [cubicHarmonicExcess_eq]
  calc
    _ ≤ ∫ t, ‖F t‖^2 ∂unitFrequencyMeasure := by
      apply integral_mono (Complex.continuous_re.comp hc |>.pow 2).integrableOn_Icc (hc.norm.pow 2).integrableOn_Icc
      intro t
      change (F t).re^2 ≤ ‖F t‖^2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ = (((U ×ˢ U).filter (fun p => harmonicFreq P p.1 = harmonicFreq P p.2)).card : ℝ) := by
      change (∫ t in Set.Icc (0 : ℝ) 1, ‖F t‖^2) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact collision_energy _ _
    _ ≤ _ := by
      convert hbound M hM A hA A.card (by simpa using card_le_card hA) using 1
      ring

/-- At every height only the peaks with insufficient total harmonic excess
can contribute more than the target allowance. -/
theorem cubicLargeValues_le_harmonic_remainder (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ u : ℝ,
      u^8 * cubicLargeValues P A u ≤ C * (M : ℝ)^η * (A.card : ℝ)^5 +
        u^8 * unitFrequencyMeasure.real {t | u ≤ ‖cubicWeylSum P A t‖ ∧
          (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4} := by
  classical
  obtain ⟨C,hC,hm⟩ := cubicHarmonicExcess_second_moment P hP η hη
  refine ⟨C,hC,?_⟩
  intro M hM A hA u
  let N : ℝ := A.card
  let H := cubicHarmonicExcess P A
  let E := {t | u^4 ≤ N*|H t|}
  let R := {t | u ≤ ‖cubicWeylSum P A t‖ ∧ N*|H t| < u^4}
  have hH : Continuous H := by
    unfold H cubicHarmonicExcess
    exact continuous_finsetSum _ fun k _ => ((continuous_cubicWeylSum P A).comp
      (continuous_const.mul continuous_id) |>.norm.pow 2).sub continuous_const
  have hE : MeasurableSet E := (isClosed_le continuous_const (continuous_const.mul hH.abs)).measurableSet
  have hm' : u^8 * unitFrequencyMeasure.real E ≤ N^2 * (∫ t, (H t)^2 ∂unitFrequencyMeasure) := by
    calc
      _ = ∫ t, E.indicator (fun _ : ℝ => u^8) t ∂unitFrequencyMeasure := by
        rw [integral_indicator_const _ hE]; ring
      _ ≤ ∫ t, N^2*(H t)^2 ∂unitFrequencyMeasure := by
        apply integral_mono ((integrable_const _).indicator hE) (continuous_const.mul (hH.pow 2)).integrableOn_Icc
        intro t
        by_cases ht : t ∈ E
        · rw [Set.indicator_of_mem ht]
          have hh := pow_le_pow_left₀ (by positivity : 0 ≤ u^4) (show u^4 ≤ N*|H t| from ht) 2
          change u^8 ≤ N^2*(H t)^2
          simpa only [← pow_mul,mul_pow,sq_abs] using hh
        · rw [Set.indicator_of_notMem ht]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = _ := integral_const_mul _ _
  have hsub : {t | u ≤ ‖cubicWeylSum P A t‖} ⊆ E ∪ R := by
    intro t ht
    by_cases he : u^4 ≤ N*|H t|
    · exact Or.inl he
    · exact Or.inr ⟨ht,lt_of_not_ge he⟩
  have hmeas := (measureReal_mono (μ := unitFrequencyMeasure) hsub).trans (measureReal_union_le _ _)
  calc
    _ ≤ u^8 * (unitFrequencyMeasure.real E + unitFrequencyMeasure.real R) :=
      mul_le_mul_of_nonneg_left hmeas (by positivity)
    _ = _ := mul_add _ _ _
    _ ≤ N^2*(C*(M : ℝ)^η*N^3) + u^8*unitFrequencyMeasure.real R :=
      by exact add_le_add (hm'.trans (mul_le_mul_of_nonneg_left (hm M hM A hA) (sq_nonneg N))) le_rfl
    _ = _ := by dsimp only [N,R,H]; ring

/-- Only peaks between the fourth-moment band and the harmonic upper band
with insufficient harmonic excess are needed for the frozen statement. -/
theorem frozen_of_interior_cubic_peaks
    (hInterior : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
        (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
        (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
        (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
          ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
        (∀ U V : Finset ℕ, U ∪ V = A → (M : ℝ) ^ (ε / 4) * A.card <
          ((supportDifferences (U.image (fun n : ℕ => (n : ℤ)))).card +
           (supportDifferences (V.image (fun n : ℕ => (n : ℤ)))).card : ℝ)) →
        ∀ u : ℝ, 0 < u → (M : ℝ) ^ (ε / 4) * (A.card : ℝ) ^ 3 < u ^ 4 →
          (M : ℝ)^(ε/2) < 16 * ((A.card : ℝ)^2-u^2) →
          u^8 * unitFrequencyMeasure.real {t | u ≤ ‖cubicWeylSum P A t‖ ∧
            (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4} ≤
            B * (M : ℝ)^(ε/2) * (A.card : ℝ)^5) :
    FrozenStatement := by
  apply frozen_of_middle_cubic_large_values
  apply middle_cubic_large_values_of_high_levels
  intro P hP ε hε hhalf
  obtain ⟨B,hB,hmid⟩ := hInterior P hP ε hε hhalf
  obtain ⟨C,hC,hupper⟩ := cubicLargeValues_top_band P hP ε hε
  obtain ⟨D,hD,hrem⟩ := cubicLargeValues_le_harmonic_remainder P hP (ε/2) (by positivity)
  refine ⟨max (D+B) C,by positivity,?_⟩
  intro M hM A hA hlo hhi hd hs u hu hlow
  by_cases htop : 16*((A.card : ℝ)^2-u^2) ≤ (M : ℝ)^(ε/2)
  · exact (hupper M hM A hA u hu.le htop).trans (by gcongr; exact le_max_right _ _)
  · have hm := hmid M hM A hA hlo hhi hd hs u hu hlow (lt_of_not_ge htop)
    calc
      _ ≤ _ := hrem M hM A hA u
      _ ≤ D*(M : ℝ)^(ε/2)*(A.card : ℝ)^5 + B*(M : ℝ)^(ε/2)*(A.card : ℝ)^5 :=
        by exact add_le_add le_rfl hm
      _ = (D+B)*(M : ℝ)^(ε/2)*(A.card : ℝ)^5 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end GoldbachCubicDifferenceSupport


namespace GoldbachCubicDifferenceSupport

open Finset MeasureTheory WeycherDiagonalMoment

/-- The fourth finite difference of a cubic is zero. -/
theorem cubic_eval_four_shift (P : Polynomial ℤ) (hP : P.natDegree = 3) (x s : ℤ) :
    P.eval x = 4 * P.eval (x + s) - 6 * P.eval (x + 2 * s) +
      4 * P.eval (x + 3 * s) - P.eval (x + 4 * s) := by
  rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 4 by omega)]
  simp only [Polynomial.eval_finsetSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- Exponentiating the finite-difference identity gives a multiplicative, not
additive, relation among the four shifted phase functions. -/
theorem cubic_mode_four_shift (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (x s : ℤ) (t : ℝ) :
    mode (P.eval x) t =
      mode (P.eval (x+s)) t ^ 4 * (starRingEnd ℂ) (mode (P.eval (x+2*s)) t) ^ 6 *
        mode (P.eval (x+3*s)) t ^ 4 * (starRingEnd ℂ) (mode (P.eval (x+4*s)) t) := by
  have hpow (d : ℤ) (n : ℕ) : mode d t ^ n = mode ((n : ℤ) * d) t := by
    unfold mode
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [hpow, mode_conj, mode_mul]
  congr 1
  rw [cubic_eval_four_shift P hP x s]
  push_cast
  ring

/-- A signed lower bound for the harmonic excess at a peak converts the
second moment into a large-value estimate. The linear term is signed: replacing
it by an absolute value would not give a lower bound on the residual set. -/
theorem cubicResidual_le_of_signed_harmonic_lower
    (P : Polynomial ℤ) (A : Finset ℕ) (u C L D : ℝ)
    (hu : 0 < u) (hC : 0 < C) (hD : 0 < D)
    (hLower : ∀ t : ℝ, u ≤ ‖cubicWeylSum P A t‖ →
      (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4 →
      u^4 ≤ L * (A.card : ℝ)^3 + C * (A.card : ℝ) * cubicHarmonicExcess P A t)
    (hHigh : 2 * L * (A.card : ℝ)^3 < u^4)
    (hSecond : ∫ t, (cubicHarmonicExcess P A t)^2
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ D * (A.card : ℝ)^3) :
    u^8 * (volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {t | u ≤ ‖cubicWeylSum P A t‖ ∧
        (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4} ≤
      4 * C^2 * D * (A.card : ℝ)^5 := by
  let N : ℝ := A.card
  let H := cubicHarmonicExcess P A
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let R := {t | u ≤ ‖cubicWeylSum P A t‖ ∧ N * |H t| < u^4}
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hS : Continuous (cubicWeylSum P A) := by
    unfold cubicWeylSum charSum mode
    fun_prop
  have hH : Continuous H := by
    unfold H cubicHarmonicExcess
    exact continuous_finsetSum _ fun k _ => ((hS.comp
      (continuous_const.mul continuous_id) |>.norm.pow 2).sub continuous_const)
  have hR : MeasurableSet R :=
    ((isClosed_le continuous_const hS.norm).measurableSet).inter
      (isOpen_lt (continuous_const.mul hH.abs) continuous_const).measurableSet
  have hpoint (t : ℝ) (ht : t ∈ R) : u^4 ≤ 2 * C * N * |H t| := by
    have hl := hLower t ht.1 ht.2
    have hh : u^4 ≤ 2 * C * N * H t := by
      change u^4 ≤ L * N^3 + C * N * H t at hl
      change 2 * L * N^3 < u^4 at hHigh
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self (H t)) (by positivity))
  change u^8 * μ.real R ≤ 4 * C^2 * D * N^5
  change (∫ t, (H t)^2 ∂μ) ≤ D * N^3 at hSecond
  calc
    _ = ∫ t, R.indicator (fun _ : ℝ => u^8) t ∂μ := by
      rw [integral_indicator_const _ hR]
      ring
    _ ≤ ∫ t, 4 * C^2 * N^2 * (H t)^2 ∂μ := by
      apply integral_mono ((integrable_const _).indicator hR)
        (continuous_const.mul (hH.pow 2)).integrableOn_Icc
      intro t
      by_cases ht : t ∈ R
      · rw [Set.indicator_of_mem ht]
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ u^4) (hpoint t ht) 2
        calc
          u^8 = (u^4)^2 := by ring
          _ ≤ (2 * C * N * |H t|)^2 := hs
          _ = 4 * C^2 * N^2 * (H t)^2 := by rw [mul_pow, sq_abs]; ring
      · rw [Set.indicator_of_notMem ht]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
          (sq_nonneg N)) (sq_nonneg (H t))
    _ = 4 * C^2 * N^2 * (∫ t, (H t)^2 ∂μ) := by rw [integral_const_mul]
    _ ≤ 4 * C^2 * N^2 * (D * N^3) :=
      mul_le_mul_of_nonneg_left hSecond (by positivity)
    _ = 4 * C^2 * D * N^5 := by ring

/-- The remaining inverse estimate after the shift/product calculation. -/
def InteriorCubicHarmonicLower : Prop :=
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
      (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
      (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
        ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
      (∀ U V : Finset ℕ, U ∪ V = A → (M : ℝ) ^ (ε / 4) * A.card <
        ((supportDifferences (U.image (fun n : ℕ => (n : ℤ)))).card +
         (supportDifferences (V.image (fun n : ℕ => (n : ℤ)))).card : ℝ)) →
      ∀ u : ℝ, 0 < u → (M : ℝ) ^ (ε / 4) * (A.card : ℝ)^3 < u^4 →
        (M : ℝ)^(ε/2) < 16 * ((A.card : ℝ)^2-u^2) →
        ∀ t : ℝ, u ≤ ‖cubicWeylSum P A t‖ →
          (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4 →
          u^4 ≤ ((M : ℝ)^(ε/4) / 2) * (A.card : ℝ)^3 +
            C * (A.card : ℝ) * cubicHarmonicExcess P A t

/-- The inverse harmonic bound is sufficient for the original frozen target. -/
theorem frozen_of_interior_cubic_harmonic_lower
    (hLower : InteriorCubicHarmonicLower) : FrozenStatement := by
  apply frozen_of_interior_cubic_peaks
  intro P hP ε hε hhalf
  obtain ⟨C,hC,hl⟩ := hLower P hP ε hε hhalf
  obtain ⟨D,hD,hm⟩ := cubicHarmonicExcess_second_moment P hP (ε/2) (by positivity)
  refine ⟨4*C^2*D,by positivity,?_⟩
  intro M hM A hA hlo hhi hd hs u hu hlow htop
  have hb := cubicResidual_le_of_signed_harmonic_lower P A u C
    ((M : ℝ)^(ε/4)/2) (D*(M : ℝ)^(ε/2)) hu hC (by positivity)
    (hl M hM A hA hlo hhi hd hs u hu hlow htop) (by convert hlow using 1 <;> ring)
    (hm M hM A hA)
  calc
    _ ≤ 4 * C^2 * (D*(M : ℝ)^(ε/2)) * (A.card : ℝ)^5 := hb
    _ = _ := by ring

/-- The remaining inverse estimate with the harmonic excess measured in
magnitude, avoiding any assumption about its sign. -/
def InteriorCubicHarmonicMagnitude : Prop :=
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (M : ℝ) ^ (3 * ε / 4) < (A.card : ℝ) →
      (A.card : ℝ) < (M : ℝ) ^ (1 - 3 * ε / 4) →
      (M : ℝ) ^ (3 * ε / 4) * (A.card : ℝ) <
        ((supportDifferences (A.image (fun n : ℕ => (n : ℤ)))).card : ℝ) →
      (∀ U V : Finset ℕ, U ∪ V = A → (M : ℝ) ^ (ε / 4) * A.card <
        ((supportDifferences (U.image (fun n : ℕ => (n : ℤ)))).card +
         (supportDifferences (V.image (fun n : ℕ => (n : ℤ)))).card : ℝ)) →
      ∀ u : ℝ, 0 < u → (M : ℝ) ^ (ε / 4) * (A.card : ℝ)^3 < u^4 →
        (M : ℝ)^(ε/2) < 16 * ((A.card : ℝ)^2-u^2) →
        ∀ t : ℝ, u ≤ ‖cubicWeylSum P A t‖ →
          (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4 →
          u^4 ≤ ((M : ℝ)^(ε/4) / 2) * (A.card : ℝ)^3 +
            C * (A.card : ℝ) * |cubicHarmonicExcess P A t|

/-- A lower bound involving the magnitude of the harmonic excess at a peak
converts its second moment into the same large-value estimate. -/
theorem cubicResidual_le_of_abs_harmonic_magnitude
    (P : Polynomial ℤ) (A : Finset ℕ) (u C L D : ℝ)
    (hu : 0 < u) (hC : 0 < C) (hD : 0 < D)
    (hLower : ∀ t : ℝ, u ≤ ‖cubicWeylSum P A t‖ →
      (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4 →
      u^4 ≤ L * (A.card : ℝ)^3 + C * (A.card : ℝ) * |cubicHarmonicExcess P A t|)
    (hHigh : 2 * L * (A.card : ℝ)^3 < u^4)
    (hSecond : ∫ t, (cubicHarmonicExcess P A t)^2
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ D * (A.card : ℝ)^3) :
    u^8 * (volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {t | u ≤ ‖cubicWeylSum P A t‖ ∧
        (A.card : ℝ) * |cubicHarmonicExcess P A t| < u^4} ≤
      4 * C^2 * D * (A.card : ℝ)^5 := by
  let N : ℝ := A.card
  let H := cubicHarmonicExcess P A
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let R := {t | u ≤ ‖cubicWeylSum P A t‖ ∧ N * |H t| < u^4}
  have hS : Continuous (cubicWeylSum P A) := by
    unfold cubicWeylSum charSum mode
    fun_prop
  have hH : Continuous H := by
    unfold H cubicHarmonicExcess
    exact continuous_finsetSum _ fun k _ => ((hS.comp
      (continuous_const.mul continuous_id) |>.norm.pow 2).sub continuous_const)
  have hR : MeasurableSet R :=
    ((isClosed_le continuous_const hS.norm).measurableSet).inter
      (isOpen_lt (continuous_const.mul hH.abs) continuous_const).measurableSet
  have hpoint (t : ℝ) (ht : t ∈ R) : u^4 ≤ 2 * C * N * |H t| := by
    have hl := hLower t ht.1 ht.2
    change u^4 ≤ L * N^3 + C * N * |H t| at hl
    change 2 * L * N^3 < u^4 at hHigh
    linarith
  change u^8 * μ.real R ≤ 4 * C^2 * D * N^5
  change (∫ t, (H t)^2 ∂μ) ≤ D * N^3 at hSecond
  calc
    _ = ∫ t, R.indicator (fun _ : ℝ => u^8) t ∂μ := by
      rw [integral_indicator_const _ hR]
      ring
    _ ≤ ∫ t, 4 * C^2 * N^2 * (H t)^2 ∂μ := by
      apply integral_mono ((integrable_const _).indicator hR)
        (continuous_const.mul (hH.pow 2)).integrableOn_Icc
      intro t
      by_cases ht : t ∈ R
      · rw [Set.indicator_of_mem ht]
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ u^4) (hpoint t ht) 2
        calc
          u^8 = (u^4)^2 := by ring
          _ ≤ (2 * C * N * |H t|)^2 := hs
          _ = 4 * C^2 * N^2 * (H t)^2 := by rw [mul_pow, sq_abs]; ring
      · rw [Set.indicator_of_notMem ht]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
          (sq_nonneg N)) (sq_nonneg (H t))
    _ = 4 * C^2 * N^2 * (∫ t, (H t)^2 ∂μ) := by rw [integral_const_mul]
    _ ≤ 4 * C^2 * N^2 * (D * N^3) :=
      mul_le_mul_of_nonneg_left hSecond (by positivity)
    _ = 4 * C^2 * D * N^5 := by ring

/-- The inverse harmonic-magnitude bound is sufficient for the original frozen
target, with the same constant as in the signed formulation. -/
theorem frozen_of_interior_cubic_harmonic_magnitude
    (hMag : InteriorCubicHarmonicMagnitude) : FrozenStatement := by
  apply frozen_of_interior_cubic_peaks
  intro P hP ε hε hhalf
  obtain ⟨C,hC,hl⟩ := hMag P hP ε hε hhalf
  obtain ⟨D,hD,hm⟩ := cubicHarmonicExcess_second_moment P hP (ε/2) (by positivity)
  refine ⟨4*C^2*D,by positivity,?_⟩
  intro M hM A hA hlo hhi hd hs u hu hlow htop
  have hb := cubicResidual_le_of_abs_harmonic_magnitude P A u C
    ((M : ℝ)^(ε/4)/2) (D*(M : ℝ)^(ε/2)) hu hC (by positivity)
    (hl M hM A hA hlo hhi hd hs u hu hlow htop) (by convert hlow using 1 <;> ring)
    (hm M hM A hA)
  calc
    _ ≤ 4 * C^2 * (D*(M : ℝ)^(ε/2)) * (A.card : ℝ)^5 := hb
    _ = _ := by ring

end GoldbachCubicDifferenceSupport
