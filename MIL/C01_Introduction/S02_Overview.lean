module
public import MIL.Common

open Nat

-- SOLUTIONS:
-- There are no exercises in this section.
/- TEXT:
.. _overview:

개요
------------

간단히 말해, Lean을 사용하면 *의존 타입 이론(dependent type theory)*\ 이라는 형식 언어로
복잡한 표현식을 작성할 수 있습니다.

.. index:: check, commands ; check

모든 표현식에는 *타입(type)*\ 이 있습니다. `#check` 명령으로 표현식의 타입을 확인할 수 있습니다.
예를 들어, `ℕ`\ 이나 `ℕ → ℕ` 타입의 표현식은
자연수나 함수 같은 수학적 대상을 나타냅니다.
TEXT. -/
-- These are pieces of data.
-- QUOTE:
#check 2 + 2

def f (x : ℕ) :=
  x + 3

#check f
-- QUOTE.

/- TEXT:

수학적 명제는 `Prop` 타입의 표현식으로 나타냅니다.
TEXT. -/
-- These are propositions, of type `Prop`.
-- QUOTE:
#check 2 + 2 = 4

def FermatLastTheorem :=
  ∀ x y z n : ℕ, n > 2 ∧ x * y * z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

#check FermatLastTheorem
-- QUOTE.

/- TEXT:

표현식의 타입이 명제 `P`\ 라면, 그 표현식은 `P`\ 의 증명입니다.
이때 명제 `P` 자체의 타입은 `Prop`\ 입니다.
TEXT. -/
-- These are proofs of propositions.
-- QUOTE:
theorem easy : 2 + 2 = 4 :=
  rfl

#check easy

theorem hard : FermatLastTheorem :=
  sorry

#check hard
-- QUOTE.

/- TEXT:

``FermatLastTheorem`` 타입의 표현식을 작성하고
Lean이 이를 해당 타입의 항으로 인정한다면, 정말 대단한 일을 해낸 셈입니다.
(``sorry``\ 를 쓰는 것은 반칙이며, Lean도 그 사실을 알고 있습니다.)
이제 어떤 게임인지 알았으니, 규칙을 익혀 봅시다.

이 책과 `Theorem Proving in Lean <https://lean-lang.org/theorem_proving_in_lean4/>`_\ 은
서로 보완하는 튜토리얼입니다.
*Theorem Proving in Lean*\ 은 Lean의 논리적 기반과 핵심 문법을 더 자세히 설명합니다.
새 식기세척기를 쓰기 전에 사용 설명서를 처음부터 끝까지 읽는 편이라면
*Theorem Proving in Lean*\ 이 잘 맞습니다.
일단 *시작* 버튼부터 누르고 냄비 세척 기능은 나중에 알아보는 편이라면,
*Mathematics in Lean*\ 으로 시작하고 필요할 때 *Theorem Proving in Lean*\ 을 참고하면 됩니다.

*Mathematics in Lean*\ 은 *Theorem Proving in Lean*\ 보다
*전술(tactic)* 사용을 훨씬 더 강조합니다.
Lean에서 복잡한 표현식을 작성하는 방법은 두 가지입니다.
표현식을 적절한 텍스트로 직접 작성하거나,
Lean에 *지시*\ 를 내려 표현식을 만들게 할 수 있습니다.
예를 들어, 다음은 ``n``\ 이 짝수일 때 ``m * n``\ 도 짝수임을 증명하는 표현식입니다.
TEXT. -/
-- Here are some proofs.
-- QUOTE:
example : ∀ m n : Nat, Even n → Even (m * n) := fun m n ⟨k, (hk : n = k + k)⟩ ↦
  have hmn : m * n = m * k + m * k := by rw [hk, mul_add]
  show ∃ l, m * n = l + l from ⟨_, hmn⟩
-- QUOTE.

/- TEXT:

이 *증명항(proof term)*\ 은 한 줄로 줄일 수도 있습니다.
TEXT. -/
-- QUOTE:
example : ∀ m n : Nat, Even n → Even (m * n) :=
fun m n ⟨k, hk⟩ ↦ ⟨m * k, by rw [hk, mul_add]⟩
-- QUOTE.

/- TEXT:

같은 정리를 *전술로 증명*\ 하면 다음과 같습니다.
``--``\ 로 시작하는 줄은 주석이므로 Lean이 무시합니다.
TEXT. -/
-- QUOTE:
example : ∀ m n : Nat, Even n → Even (m * n) := by
  -- Say `m` and `n` are natural numbers, and assume `n = 2 * k`.
  rintro m n ⟨k, hk⟩
  -- We need to prove `m * n` is twice a natural number. Let's show it's twice `m * k`.
  use m * k
  -- Substitute for `n`,
  rw [hk]
  -- and now it's obvious.
  ring
-- QUOTE.

/- TEXT:

VS Code에서 증명을 한 줄씩 입력하면 Lean이 별도의 창에 *증명 상태(proof state)*\ 를 표시합니다.
지금까지 확인한 사실과 아직 증명해야 할 목표를 볼 수 있습니다.
커서를 옮길 때마다 그 위치의 증명 상태가 표시되므로,
각 줄을 짚어 가며 증명 과정을 다시 살펴볼 수도 있습니다.

이 예제의 첫 줄은 ``m``\ 과 ``n``\ 을 도입합니다. 이때 원한다면 이름을 바꿀 수도 있습니다.
또한 ``Even n`` 가정을 분해해 ``k``\ 를 도입하고, ``n = 2 * k``\ 라는 가정을 얻습니다.
둘째 줄의 ``use m * k``\ 는 ``m * n``\ 이 짝수임을 보이기 위해
``m * n = 2 * (m * k)``\ 를 증명하겠다는 뜻입니다.
다음 줄의 ``rw`` 전술은 목표에 있는 ``n``\ 을 ``2 * k``\ 로 바꿉니다.
``rw``\ 는 "rewrite", 즉 "다시 쓰기"의 약자입니다.
마지막으로 ``ring`` 전술이 남은 목표 ``m * (2 * k) = 2 * (m * k)``\ 를 증명합니다.

증명을 작은 단계로 나누고 단계마다 피드백을 받을 수 있다는 점은 큰 장점입니다.
그래서 증명항을 직접 쓰는 것보다 전술로 증명하는 편이 더 쉽고 빠를 때가 많습니다.
두 방식을 엄격히 나눌 필요는 없습니다.
앞선 예제의 ``by rw [hk, mul_add]``\ 처럼 증명항 안에서 전술을 쓸 수도 있습니다.
반대로 전술 증명 안에서 짧은 증명항을 쓰면 편리한 경우도 앞으로 살펴봅니다.
이 책에서는 주로 전술을 사용해 증명하는 방법을 다룹니다.

앞선 예제는 전술을 사용해도 한 줄로 증명할 수 있습니다.
TEXT. -/
-- QUOTE:
example : ∀ m n : Nat, Even n → Even (m * n) := by
  rintro m n ⟨k, hk⟩; use m * k; rw [hk]; ring
-- QUOTE.

/- TEXT:

지금까지는 전술로 증명의 각 단계를 직접 진행했습니다.
전술은 더 긴 계산이나 여러 단계의 추론을 자동으로 처리하는 데도 쓸 수 있습니다.
예를 들어 Lean의 단순화기(simplifier)에 짝수와 홀수에 관한 명제를 단순화하는 규칙을 지정하면,
앞선 정리를 자동으로 증명할 수 있습니다.
TEXT. -/
-- QUOTE:
example : ∀ m n : Nat, Even n → Even (m * n) := by
  intros; simp [*, parity_simps]
-- QUOTE.

/- TEXT:

*Theorem Proving in Lean*\ 은 Lean의 핵심 기능과 내장 전술만 사용합니다.
반면 *Mathematics in Lean*\ 은 강력한 기능을 갖추고 꾸준히 확장되는 Lean 라이브러리,
*Mathlib*\ 을 활용합니다.
덕분에 라이브러리에 있는 수학적 대상과 정리를 다루는 방법뿐 아니라,
여러 유용한 전술도 소개할 수 있습니다.
다만 이 책에서 라이브러리 전체를 설명하지는 않습니다.
자세한 문서는 `커뮤니티 웹사이트 <https://leanprover-community.github.io/>`_\ 에서 볼 수 있습니다.
이 책에서는 수학을 형식화할 때 필요한 사고방식과 어디서부터 시작하면 좋을지를 안내합니다.
이를 바탕으로 라이브러리를 직접 살펴보며 필요한 내용을 찾을 수 있도록 하는 것이 목표입니다.

대화형 정리 증명은 배우기 어렵고, 때로는 답답하게 느껴질 수 있습니다.
하지만 Lean 커뮤니티는 초보자를 반갑게 맞이합니다.
`Lean Zulip 채팅 그룹 <https://leanprover.zulipchat.com/>`_\ 에서는 언제든 질문하고 도움을 받을 수 있습니다.
그곳에서 여러분을 만나기를 기대합니다.
머지않아 여러분도 다른 사람의 질문에 답하고 *Mathlib* 개발에 기여하게 되리라 믿습니다.

도전할 준비가 되었다면, 직접 시작해 연습문제를 풀어 보세요.
궁금한 점은 Zulip에서 묻고, 그 과정을 즐겨 보세요.
다만 마음의 준비는 해 두세요.
대화형 정리 증명을 하다 보면 수학과 수학적 추론을 근본적으로 새로운 방식으로 생각하게 될 것입니다.
여러분의 삶도 이전과는 달라질지 모릅니다.

*감사의 글.* 이 튜토리얼을 VS Code에서 실행할 수 있도록 환경을 마련해 준 Gabriel Ebner와,
Lean 4 포팅을 도와준 Kim Morrison과 Mario Carneiro에게 감사드립니다.

도움을 주고 오류를 바로잡아 준 다음 분들께도 감사드립니다.
Takeshi Abe,
Julian Berman, Alex Best, Axel Boldt, Thomas Browning,
Bulwi Cha, Hanson Char, Bryan Gin-ge Chen, Steven Clontz, Mauricio Collaris, Johan Commelin,
Mark Czubin,
Alexandru Duca,
Pierpaolo Frasa,
Denis Gorbachev, Winston de Greef, Darij Grinberg, Mathieu Guay-Paquet,
Rik Heurter, Marc Huisinga,
Benjamin Jones,
Julian Külshammer,
Victor Liu, Jimmy Lu,
Martin C. Martin, Giovanni Mascellani, John McDowell, Joseph McKinsey, Bhavik Mehta, Sebastian Miele, Isaiah Mindich,
Kabelo Moiloa, Hunter Monroe, Pietro Monticone,
Oliver Nash, Emanuelle Natale, Filippo A. E. Nuccio,
Pim Otte,
Nicolas Rolland, Keith Rush,
Yannick Seurin, Guilherme Silva, Bernardo Subercaseaux,
Pedro Sánchez Terraf, Matthew Toohey, Alistair Tucker,
Floris van Doorn, Veniamin Viflyantsev,
Eric Wieser 외 여러 분.

이 작업은 Hoskinson Center for Formal Mathematics의 지원을 일부 받았습니다.
TEXT. -/
