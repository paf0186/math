import Young.Quaternion
import Young.Density

open Matrix
namespace Young.Quaternion

def twist : Matrix Four Four ℝ :=
  !![-1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0]

theorem twist_orth : twist * twistᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,twist,Matrix.one_apply]

theorem twist_symmetric (a b c d e f : ℝ) :
    (left a b c c * twist * (right d e f f)ᵀ)ᵀ =
      left a b c c * twist * (right d e f f)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transpose_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> simp [left, right, twist] <;> ring

end Young.Quaternion

namespace Young

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ]

theorem skew_lifts (P : ι → ι → Matrix σ σ ℝ) (K : κ → κ → Matrix σ σ ℝ)
    (hp : ∀ i j, P j i = -P i j) (hk : ∀ i j, K j i = K i j)
    (symm : ∀ i j a b, (P i j * (K a b)ᵀ)ᵀ = P i j * (K a b)ᵀ) :
    liftLeft P * (liftRight K)ᵀ = -(liftRight K * (liftLeft P)ᵀ) := by
  ext ⟨i,a,u⟩ ⟨j,b,v⟩
  have eq : P i j * (K b a)ᵀ = -(K a b * (P j i)ᵀ) := by
    rw [hp i j,hk a b,transpose_neg,mul_neg,neg_neg]
    simpa only [transpose_mul,transpose_transpose] using (symm i j a b).symm
  simpa [liftLeft,liftRight,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite] using
    congrArg (fun M : Matrix σ σ ℝ => M u v) eq

theorem skew_sum_gram {P K : Matrix ι ι ℝ} {v w : ℝ}
    (hp : P * Pᵀ = v • 1) (hk : K * Kᵀ = w • 1)
    (skew : P * Kᵀ = -(K * Pᵀ)) :
    (P+K) * (P+K)ᵀ = (v+w) • 1 := by
  rw [transpose_add,add_mul,mul_add,mul_add,hp,hk,skew,add_smul]
  abel

theorem order16 {n b d p : ℕ} (hb : R (4*n) b) (hd : R (4*n) d)
    (hg : b.gcd d ∣ 4) (hle : b*d ≤ 4*p) (hp : H (4*p)) : H (16*(p*n)) := by
  rw [show 16*(p*n) = 4*n*(4*p) by ring]
  exact (hb.fit hd (dvd_mul_of_dvd_left hg p) hle).fill hp

end Young
