import QUniform.Tracks.Index.Block0
import QUniform.Tracks.Index.Block1
import QUniform.Tracks.Index.Block2
import QUniform.Tracks.Index.Block3
import QUniform.Tracks.Index.Block4
import QUniform.Tracks.Index.Block5
import QUniform.Tracks.Index.Block6
import QUniform.Tracks.Index.Block7
import QUniform.Tracks.Index.Block8
import QUniform.Tracks.Index.Block9
import QUniform.Tracks.Index.Block10
import QUniform.Tracks.Index.Block11
import QUniform.Tracks.Index.Block12
import QUniform.Tracks.Index.Block13
import QUniform.Tracks.Index.Block14
import QUniform.Tracks.Index.Block15
import QUniform.Tracks.Index.Block16
import QUniform.Tracks.Index.Block17
import QUniform.Tracks.Index.Block18
import QUniform.Tracks.Index.Block19
import QUniform.Tracks.Index.Block20

namespace QUniform.Tracks.Index
open Data

def clauses : Array Clause := #[
  entry0,entry1,entry2,entry3,entry4,entry5,entry6,entry7,entry8,entry9,entry10,entry11,entry12,entry13,entry14,entry15,
  entry16,entry17,entry18,entry19,entry20,entry21,entry22,entry23,entry24,entry25,entry26,entry27,entry28,entry29,entry30,entry31,
  entry32,entry33,entry34,entry35,entry36,entry37,entry38,entry39,entry40,entry41,entry42,entry43,entry44,entry45,entry46,entry47,
  entry48,entry49,entry50,entry51,entry52,entry53,entry54,entry55,entry56,entry57,entry58,entry59,entry60,entry61,entry62,entry63,
  entry64,entry65,entry66,entry67,entry68,entry69,entry70,entry71,entry72,entry73,entry74,entry75,entry76,entry77,entry78,entry79,
  entry80,entry81,entry82,entry83,entry84,entry85,entry86,entry87,entry88,entry89,entry90,entry91,entry92,entry93,entry94,entry95,
  entry96,entry97,entry98,entry99,entry100,entry101,entry102,entry103,entry104,entry105,entry106,entry107,entry108,entry109,entry110,entry111,
  entry112,entry113,entry114,entry115,entry116,entry117,entry118,entry119,entry120,entry121,entry122,entry123,entry124,entry125,entry126,entry127,
  entry128,entry129,entry130,entry131,entry132,entry133,entry134,entry135,entry136,entry137,entry138,entry139,entry140,entry141,entry142,entry143,
  entry144,entry145,entry146,entry147,entry148,entry149,entry150,entry151,entry152,entry153,entry154,entry155,entry156,entry157,entry158,entry159,
  entry160,entry161,entry162,entry163,entry164,entry165,entry166,entry167,entry168,entry169,entry170,entry171,entry172,entry173,entry174,entry175,
  entry176,entry177,entry178,entry179,entry180,entry181,entry182,entry183,entry184,entry185,entry186,entry187,entry188,entry189,entry190,entry191,
  entry192,entry193,entry194,entry195,entry196,entry197,entry198,entry199,entry200,entry201,entry202,entry203,entry204,entry205,entry206,entry207,
  entry208,entry209,entry210,entry211,entry212,entry213,entry214,entry215,entry216,entry217,entry218,entry219,entry220,entry221,entry222,entry223,
  entry224,entry225,entry226,entry227,entry228,entry229,entry230,entry231,entry232,entry233,entry234,entry235,entry236,entry237,entry238,entry239,
  entry240,entry241,entry242,entry243,entry244,entry245,entry246,entry247,entry248,entry249,entry250,entry251,entry252,entry253,entry254,entry255,
  entry256,entry257,entry258,entry259,entry260,entry261,entry262,entry263,entry264,entry265,entry266,entry267,entry268,entry269,entry270,entry271,
  entry272,entry273,entry274,entry275,entry276,entry277,entry278,entry279,entry280,entry281,entry282,entry283,entry284,entry285,entry286,entry287,
  entry288,entry289,entry290,entry291,entry292,entry293,entry294,entry295,entry296,entry297,entry298,entry299,entry300,entry301,entry302,entry303,
  entry304,entry305,entry306,entry307,entry308,entry309,entry310,entry311,entry312,entry313,entry314,entry315,entry316,entry317,entry318,entry319,
  entry320,entry321,entry322,entry323,entry324,entry325,entry326,entry327,entry328,entry329,entry330,entry331,entry332,entry333,entry334,entry335,
  entry336,entry337,entry338,entry339,entry340,entry341,entry342,entry343,entry344,entry345,entry346,entry347,entry348,entry349,entry350,entry351,
  entry352,entry353,entry354,entry355,entry356,entry357,entry358,entry359,entry360,entry361,entry362,entry363,entry364,entry365,entry366,entry367,
  entry368,entry369,entry370,entry371
]

def chosen (i : ℕ) : Clause := clauses[i]?.getD entry0

theorem zeroBundle : predicate 1 0 [[]] :=
  .cons (l:=[[]]) (rest:=[]) ⟨by simp, rfl, rfl⟩ .nil (.refl _)

theorem absentBundle {n : ℕ} : predicate 0 n [] := .nil

def finishers : List {i : ℕ // ∀ {n xs}, predicate i n xs → GrayPath xs} := [
  ⟨1, fun h => Cover.single (show Cover _ _ _ from h)⟩,
  ⟨2, fun h => Cover.single (show Cover _ _ _ from h.2)⟩,
  ⟨5, fun h => Cover.single (show Cover _ _ _ from h.1.1.2)⟩,
  ⟨9, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.1.2)⟩,
  ⟨14, fun h => Cover.single (show Cover _ _ _ from h.1.2.2)⟩,
  ⟨16, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.2.2)⟩,
  ⟨20, fun h => Cover.single (show Cover _ _ _ from h.2.1.2.2.1)⟩,
  ⟨25, fun h => Cover.single (show Cover _ _ _ from h.1.1.1)⟩,
  ⟨27, fun h => Cover.single (show Cover _ _ _ from h.2.1.2.1)⟩,
  ⟨32, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨38, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨44, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨45, fun h => Cover.single (show Cover _ _ _ from h.2.1.1.2)⟩,
  ⟨47, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1.1)⟩,
  ⟨48, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.2.2)⟩,
  ⟨56, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨61, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨68, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨72, fun h => Cover.single (show Cover _ _ _ from h.2.1.2.1.2)⟩,
  ⟨94, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.2)⟩,
  ⟨102, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.2)⟩,
  ⟨107, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.2.1)⟩,
  ⟨113, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.2.1)⟩,
  ⟨117, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.1.2)⟩,
  ⟨123, fun h => Cover.single (show Cover _ _ _ from h.1.1.1)⟩,
  ⟨126, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.2)⟩,
  ⟨132, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.1)⟩,
  ⟨137, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.1)⟩,
  ⟨144, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨147, fun h => Cover.single (show Cover _ _ _ from h.1.1.1)⟩,
  ⟨149, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.1)⟩,
  ⟨152, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨157, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.1)⟩,
  ⟨162, fun h => Cover.single (show Cover _ _ _ from h.1.1.2.1.2)⟩,
  ⟨168, fun h => Cover.single (show Cover _ _ _ from h.1.1.1.1)⟩,
  ⟨181, fun h => Cover.single (show Cover _ _ _ from h.1.1.1)⟩,
  ⟨187, fun h => Cover.single (show Cover _ _ _ from h.1.2.2.2)⟩
]

def rootIDs := finishers.map Subtype.val

theorem finish {i n xs} (hi : i∈rootIDs) (h : predicate i n xs) : GrayPath xs := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
  exact u.property h

end QUniform.Tracks.Index
