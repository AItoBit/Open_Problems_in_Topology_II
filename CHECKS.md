# Lean source verification record

All 71 files below passed the per-file Lean check and transitive axiom audit on 14 December 2026. Each link points to a source file. Each SHA-256 digest identifies the exact bytes that passed. These checks cover files, including reductions and special cases. Use the [results index](RESULTS.md) for the scope of each answer.

The [verification instructions](VERIFICATION.md) describe the environment and commands. To compare the hashes on a checkout with the same line endings, run the following command at the project root.

```bash
find Part* -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum
```

| Chapter | Source | Lean and axiom check | SHA-256 |
|---:|---|---|---|
| 1 | [Cleavability.lean](Part%2001%20-%20General%20Topology/01%20-%20Selected%20ordered%20space%20problems/Cleavability.lean) | Pass | `0be1dfd0b5dd9b0390a88e1ff5e0f21e8a2ef61cdc51eedc4a63281acdcaa669` |
| 1 | [DoubleArrow.lean](Part%2001%20-%20General%20Topology/01%20-%20Selected%20ordered%20space%20problems/DoubleArrow.lean) | Pass | `cfeced7636ddf9cfccbd5fd50f47de1f74ce4b1e5bc9451cd1588296f51f505e` |
| 2 | [Stars.lean](Part%2001%20-%20General%20Topology/02%20-%20Problems%20on%20star-covering%20properties/Stars.lean) | Pass | `705893db179563e1cd58287816fee2d1172c5521595b05b5dd007c54f43d84de` |
| 3 | [FunctionSpaces.lean](Part%2001%20-%20General%20Topology/03%20-%20Function%20space%20topologies/FunctionSpaces.lean) | Pass | `4abef9cf3141871cedaafe20c50f5912c644fa3d814ab3c9c6ae06152a109910` |
| 4 | [Networks.lean](Part%2001%20-%20General%20Topology/04%20-%20Spaces%20and%20mappings%20-%20special%20networks/Networks.lean) | Pass | `6407dea3178268358b1735506075b867e611970d8f84bfcf33c516fb85a83f5d` |
| 5 | [Extensions.lean](Part%2001%20-%20General%20Topology/05%20-%20Extension%20problems%20of%20real-valued%20continuous%20functions/Extensions.lean) | Pass | `681caf987915680458c083ba682d03da05e031722b61a364ef4c4ead59bb3e2c` |
| 6 | [LSigma.lean](Part%2001%20-%20General%20Topology/06%20-%20L-Sigma%28kappa%29-spaces/LSigma.lean) | Pass | `92fb3c6021fa35b4f5e3ac29128af544f7f375b83b09a5bb75c91645cd5c3bdc` |
| 7 | [Resolvability.lean](Part%2001%20-%20General%20Topology/07%20-%20Problems%20on%20%28ir%29resolvability/Resolvability.lean) | Pass | `cc256a5c8aea3ca1d9360c423f7655f4868ceab35c3f3cb7019a80d13c97426d` |
| 8 | [Games.lean](Part%2001%20-%20General%20Topology/08%20-%20Topological%20games%20and%20Ramsey%20theory/Games.lean) | Pass | `cdabc5fa2ab6e640460bcabd8f4121856b29c2a93f81f0f6718f8c42a8c9c424` |
| 9 | [Selection.lean](Part%2001%20-%20General%20Topology/09%20-%20Selection%20principles%20and%20special%20sets%20of%20reals/Selection.lean) | Pass | `968141bf93fe9433bfbddbbe0e41ccd38a22e7ff24bf704dbe71b59f36a1e65d` |
| 10 | [SetTheoretic.lean](Part%2002%20-%20Set-theoretic%20Topology/10%20-%20Introduction%20-%20Twenty%20problems%20in%20set-theoretic%20topology/SetTheoretic.lean) | Pass | `241c34b72cf8e45b899bcf93907c7f7b15846fca9429aae2c99aeb96d06ebbda` |
| 11 | [ThinTall.lean](Part%2002%20-%20Set-theoretic%20Topology/11%20-%20Thin-tall%20spaces%20and%20cardinal%20sequences/ThinTall.lean) | Pass | `2268be56807786159fe8e76be347afde5dac7a0a65185b6d979e4f4c8f4a89bd` |
| 12 | [SequentialOrder.lean](Part%2002%20-%20Set-theoretic%20Topology/12%20-%20Sequential%20order/SequentialOrder.lean) | Pass | `c6b98c1d64fb612d1023d42847fa343e210e4ee0a6cf7c6c5d10b5b22ecb4fc5` |
| 13 | [DSpaces.lean](Part%2002%20-%20Set-theoretic%20Topology/13%20-%20On%20D-spaces/DSpaces.lean) | Pass | `1ad74dd540ea29abb3c9c2a6ea71866656f4471fa7175ec5f338f02ea6c704ae` |
| 14 | [Remainders.lean](Part%2002%20-%20Set-theoretic%20Topology/14%20-%20The%20fourth%20head%20of%20beta%20N/Remainders.lean) | Pass | `441be37042d82450f8d7d963826467a1de7f46ba3257284d17849c57dc38a7e8` |
| 15 | [Stratifiable.lean](Part%2002%20-%20Set-theoretic%20Topology/15%20-%20Are%20stratifiable%20spaces%20M1/Stratifiable.lean) | Pass | `3f9b010c23ba5cd45751edea9eb9db48226cd8e0a16055fa239f3a2fc4fc3891` |
| 16 | [PerfectCompacta.lean](Part%2002%20-%20Set-theoretic%20Topology/16%20-%20Perfect%20compacta%20and%20basis%20problems%20in%20topology/PerfectCompacta.lean) | Pass | `2497c8b51c981df4a778d5e37b31e45ff3b8c7d8b3009b92b4392df9addbb0e0` |
| 17 | [Hyperspace.lean](Part%2002%20-%20Set-theoretic%20Topology/17%20-%20Selection%20problems%20for%20hyperspaces/Hyperspace.lean) | Pass | `7770a195da8ab56f6363aee37a6375223482139bdc05265eb9411db62732bbee` |
| 18 | [Efimov.lean](Part%2002%20-%20Set-theoretic%20Topology/18%20-%20Efimov%27s%20problem/Efimov.lean) | Pass | `aa77031482fb063729a398f0d8005f53a2e2d0d66ee94097203dcb8b38dfe179` |
| 19 | [MAD.lean](Part%2002%20-%20Set-theoretic%20Topology/19%20-%20Completely%20separable%20MAD%20families/MAD.lean) | Pass | `aa60bf36b9059606a22d5442303a65469715720f04de5ceed298f1cae5da81a3` |
| 20 | [GoodSpaces.lean](Part%2002%20-%20Set-theoretic%20Topology/20%20-%20Good%2C%20splendid%20and%20Jakovlev/GoodSpaces.lean) | Pass | `261cea1bd3f3d6c39ae8e58529d106032b0c481073c9ce92fc2f244f93f8a315` |
| 21 | [Homogeneous.lean](Part%2002%20-%20Set-theoretic%20Topology/21%20-%20Homogeneous%20compacta/Homogeneous.lean) | Pass | `13557a6b5fa1a09a4629fc94a82139d8c32d592e6eda0dc59a2957f3435b80ef` |
| 22 | [NormalSquares.lean](Part%2002%20-%20Set-theoretic%20Topology/22%20-%20Compact%20spaces%20with%20hereditarily%20normal%20squares/NormalSquares.lean) | Pass | `1e3cd0c4adab691c68a8d2bc8940c7c93d58a0370dc221a8b4334790a3dfd2f7` |
| 23 | [FrechetGroups.lean](Part%2002%20-%20Set-theoretic%20Topology/23%20-%20The%20metrization%20problem%20for%20Frechet%20groups/FrechetGroups.lean) | Pass | `6479d3e8ed01df31e35534da6b7a13d193b900dce13eb3ebcc1525e48157ba6e` |
| 24 | [CechStone.lean](Part%2002%20-%20Set-theoretic%20Topology/24%20-%20Cech-Stone%20remainders%20of%20discrete%20spaces/CechStone.lean) | Pass | `ab5954f21bb65b1bdcde12b6e1c5737df2f200c8b91a4241362801d9a2c18fd4` |
| 25 | [CountablyCompact.lean](Part%2002%20-%20Set-theoretic%20Topology/25%20-%20First%20countable%2C%20countably%20compact%2C%20noncompact%20spaces/CountablyCompact.lean) | Pass | `d8af932ec1e042d8f91aa21f198c006fd453b4ea5009b7cb6443696ca5050af1` |
| 26 | [LinearlyLindelof.lean](Part%2002%20-%20Set-theoretic%20Topology/26%20-%20Linearly%20Lindelof%20problems/LinearlyLindelof.lean) | Pass | `6d2f89c1d7a8c1bf011d8fa016a785e413bbec4e519ab548bf58193184e6632d` |
| 27 | [Dowker.lean](Part%2002%20-%20Set-theoretic%20Topology/27%20-%20Small%20Dowker%20spaces/Dowker.lean) | Pass | `f8141ddadd295855c69d959513971f5bd02bfeac4b844e1aee5fbcc49bc74c23` |
| 28 | [Reflection.lean](Part%2002%20-%20Set-theoretic%20Topology/28%20-%20Reflection%20of%20topological%20properties%20to%20aleph-1/Reflection.lean) | Pass | `99cfaa33ea8e92f45007c3cc6b946913012a8c142478e8160c77cfecce1bae53` |
| 29 | [Scarborough.lean](Part%2002%20-%20Set-theoretic%20Topology/29%20-%20The%20Scarborough-Stone%20problem/Scarborough.lean) | Pass | `937b6d821f6ad41d0c12e0ab72a3d323e42b2fd2a7f2b1b04d6fd3c8f967a354` |
| 30 | [Chapter30.lean](Part%2003%20-%20Continuum%20Theory/30%20-%20Questions%20in%20and%20out%20of%20context/Chapter30.lean) | Pass | `7105140e5f41e05241ddd7b32174282721561ed83968bef2ae917cfc83935e28` |
| 31 | [Chapter31.lean](Part%2003%20-%20Continuum%20Theory/31%20-%20An%20update%20on%20the%20elusive%20fixed-point%20property/Chapter31.lean) | Pass | `da9b46cb75811d4b471dbd2d9e4b2aa1b299b419e6bfcf4430ef8afda0472eb3` |
| 32 | [Chapter32.lean](Part%2003%20-%20Continuum%20Theory/32%20-%20Hyperspaces%20of%20continua/Chapter32.lean) | Pass | `f1868c0b90de242a86f8790abb36caced591a8c355227abb850e70cbd81fdb11` |
| 33 | [Chapter33.lean](Part%2003%20-%20Continuum%20Theory/33%20-%20Inverse%20limits%20and%20dynamical%20systems/Chapter33.lean) | Pass | `a4040b7d058e94b914c1309eafef0e1b632cb97b9ea2bb4d0de83cb82c68055a` |
| 34 | [Chapter34.lean](Part%2003%20-%20Continuum%20Theory/34%20-%20Indecomposable%20continua/Chapter34.lean) | Pass | `a12e1adde2b87cac6d7e720b312a6692a7f64675017be6417c0e6515dcc8ce84` |
| 35 | [Chapter35.lean](Part%2003%20-%20Continuum%20Theory/35%20-%20Open%20problems%20on%20dendroids/Chapter35.lean) | Pass | `1edb9fa032b0df1c1c051ecfe2e26f30fa3a484c239cf81d293a0f97a0767b3e` |
| 36 | [Chapter36.lean](Part%2003%20-%20Continuum%20Theory/36%20-%20One-half-Homogeneous%20continua/Chapter36.lean) | Pass | `3875105ee9a6fb7e85e74e63430a23b604d94968d282965985d331e88b892111` |
| 37 | [Chapter37.lean](Part%2003%20-%20Continuum%20Theory/37%20-%20Thirty%20open%20problems%20in%20the%20theory%20of%20homogeneous%20continua/Chapter37.lean) | Pass | `b961b1648d5d9e8277b3551461b243a7cb953d175ee538d6e65baac7837dc539` |
| 38 | [Chapter38.lean](Part%2004%20-%20Topological%20Algebra/38%20-%20Problems%20about%20the%20uniform%20structures%20of%20topological%20groups/Chapter38.lean) | Pass | `d2541116b2d554972430da5a149ecb163804ae7bb4bd0427edf7da078331aa3f` |
| 39 | [Chapter39.lean](Part%2004%20-%20Topological%20Algebra/39%20-%20On%20some%20special%20classes%20of%20continuous%20maps/Chapter39.lean) | Pass | `901de4bfb2111563cade870cb2f903f0469eb281ada902fba585f2121ee507fe` |
| 40 | [Chapter40.lean](Part%2004%20-%20Topological%20Algebra/40%20-%20Dense%20subgroups%20of%20compact%20groups/Chapter40.lean) | Pass | `ee04252ce83d1959ecf0b362932b7365920e26bd56f45964360c07d60a295d54` |
| 41 | [Chapter41.lean](Part%2004%20-%20Topological%20Algebra/41%20-%20Selected%20topics%20from%20the%20structure%20theory%20of%20topological%20groups/Chapter41.lean) | Pass | `2e3bc1eb9d2b77238a23c042a3525f3f16b02300a24f46a501f302bc984cb1a4` |
| 42 | [Chapter42.lean](Part%2004%20-%20Topological%20Algebra/42%20-%20Recent%20results%20and%20open%20questions%20relating%20Chu%20duality%20and%20Bohr%20compactifications%20of%20locally%20compact%20groups/Chapter42.lean) | Pass | `a4b1459a60c6ff0f65e1cb827bb3f88f5c28357c87f2a44d729a576bb3e2768d` |
| 43 | [Chapter43.lean](Part%2004%20-%20Topological%20Algebra/43%20-%20Topological%20transformation%20groups%20-%20selected%20topics/Chapter43.lean) | Pass | `fb3a91c075dbd67d57ec0989a4d5612e39f1235df66d75b06f32ec3584e3c611` |
| 44 | [Chapter44.lean](Part%2004%20-%20Topological%20Algebra/44%20-%20Forty-plus%20annotated%20questions%20about%20large%20topological%20groups/Chapter44.lean) | Pass | `8d9b0380e4974c85722e14082bfcbdad1c18fa2b9dc755b724b96c737678844f` |
| 45 | [Chapter45.lean](Part%2005%20-%20Dynamical%20Systems/45%20-%20Minimal%20flows/Chapter45.lean) | Pass | `ca22a3e3b0d7d3faf599adb2f3be39a88b093d6875e80089daa4672b0533919c` |
| 46 | [Chapter46.lean](Part%2005%20-%20Dynamical%20Systems/46%20-%20The%20dynamics%20of%20tiling%20spaces/Chapter46.lean) | Pass | `843b8406ae633039a525c5ae0d35db9b7b99a929723f740dad395d22d8fb78ff` |
| 47 | [Chapter47.lean](Part%2005%20-%20Dynamical%20Systems/47%20-%20Open%20problems%20in%20complex%20dynamics%20and%20complex%20topology/Chapter47.lean) | Pass | `af7aaba9607ab7cb042a95d041f5c53b0cd844c734f0fd8be2ba89542c624501` |
| 48 | [Chapter48.lean](Part%2005%20-%20Dynamical%20Systems/48%20-%20The%20topology%20and%20dynamics%20of%20flows/Chapter48.lean) | Pass | `e729e9c5d9de7fad8cca00c7b67ddbd10a43c8c0ce5e8887ac8916e8a60d724b` |
| 49 | [Chapter49.lean](Part%2006%20-%20Computer%20Science/49%20-%20Computational%20topology/Chapter49.lean) | Pass | `cd301182f09c571cc3273cc3d2196f42a014fa63956ab663293830aea0b56b41` |
| 50 | [Chapter50.lean](Part%2007%20-%20Functional%20Analysis/50%20-%20Non-smooth%20analysis%2C%20optimisation%20theory%20and%20Banach%20space%20theory/Chapter50.lean) | Pass | `7e78aca74276c62532cf10e155f96c8ae9c5f26e41e8a98ee601597890e229b4` |
| 51 | [Chapter51.lean](Part%2007%20-%20Functional%20Analysis/51%20-%20Topological%20structures%20of%20ordinary%20differential%20equations/Chapter51.lean) | Pass | `6c0980448d5eb7d25b0fc591ea1d66422c6fc66c132c29738a5c176dbdbbf10a` |
| 52 | [Chapter52.lean](Part%2007%20-%20Functional%20Analysis/52%20-%20The%20interplay%20between%20compact%20spaces%20and%20the%20Banach%20spaces%20of%20their%20continuous%20functions/Chapter52.lean) | Pass | `666724be87493dc28965aefd443c8879b0475078a155a54d35b8b4bd5ff5a370` |
| 53 | [Chapter53.lean](Part%2007%20-%20Functional%20Analysis/53%20-%20Tightness%20and%20t-equivalence/Chapter53.lean) | Pass | `57de4cb2e98d259e21760a854382e90dde83d9f93737c5c4dd688178a82f1fd3` |
| 54 | [Chapter54.lean](Part%2007%20-%20Functional%20Analysis/54%20-%20Topological%20problems%20in%20nonlinear%20and%20functional%20analysis/Chapter54.lean) | Pass | `82ecfaa403b9574b107fafe1976a25dc8016698c2e64de8b54b4c22858da01f6` |
| 55 | [Chapter55.lean](Part%2007%20-%20Functional%20Analysis/55%20-%20Twenty%20questions%20on%20metacompactness%20in%20function%20spaces/Chapter55.lean) | Pass | `83e42a7b8dd0b36273007d23cdc3e67f6c1b339da51647955119c5e78d9bf0db` |
| 56 | [Chapter56.lean](Part%2008%20-%20Dimension%20Theory/56%20-%20Open%20problems%20in%20infinite-dimensional%20topology/Chapter56.lean) | Pass | `d0c0f278562de4bfadfac2a350bc3016bbc4c7d99fcaaef1fd4c1428f53f092e` |
| 57 | [Chapter57.lean](Part%2008%20-%20Dimension%20Theory/57%20-%20Classical%20dimension%20theory/Chapter57.lean) | Pass | `fd616538e2e6aaccabc3c0461548badb96a5c887add6f1ce9034c267ed485d1c` |
| 58 | [Chapter58.lean](Part%2008%20-%20Dimension%20Theory/58%20-%20Questions%20on%20weakly%20infinite-dimensional%20spaces/Chapter58.lean) | Pass | `25219da0624012614880f780e8345d847d1c3bc998bdde7c54b3ebc2946157fd` |
| 59 | [Chapter59.lean](Part%2008%20-%20Dimension%20Theory/59%20-%20Some%20problems%20in%20the%20dimension%20theory%20of%20compacta/Chapter59.lean) | Pass | `b53ec1508c9b5ee5ce260f5feedafee02ab68a85030facd0f37bd6eb35a9502f` |
| 60 | [Chapter60.lean](Part%2009%20-%20Invited%20Problems/60%20-%20Problems%20from%20the%20Lviv%20topological%20seminar/Chapter60.lean) | Pass | `6fbc1a15d7c42b5042eb24bb5c60b0a25c071c36c03ec074008fb2290134a092` |
| 61 | [Chapter61.lean](Part%2009%20-%20Invited%20Problems/61%20-%20Problems%20from%20the%20Bizerte-Sfax-Tunis%20Seminar/Chapter61.lean) | Pass | `c902ec699127ab2616d4e7c054e0d9dcd7a3a53903666fb2d698de3034590c82` |
| 62 | [Chapter62.lean](Part%2009%20-%20Invited%20Problems/62%20-%20Cantor%20set%20problems/Chapter62.lean) | Pass | `a75e04047f6ad5b0909d41664f281c8a2189818f52ed26be68e0c05bf83eae0d` |
| 63 | [Chapter63.lean](Part%2009%20-%20Invited%20Problems/63%20-%20Problems%20from%20the%20Galway%20Topology%20Colloquium/Chapter63.lean) | Pass | `5af822e4f241a634656c38d85e3859cee287070ad5fc11134f770b3e41a871d9` |
| 64 | [Chapter64.lean](Part%2009%20-%20Invited%20Problems/64%20-%20The%20lattice%20of%20quasi-uniformities/Chapter64.lean) | Pass | `171b313bd85eb562787639f43e1c9ae08cda7ca2eb46018e77dc22d23bf32584` |
| 65 | [Chapter65.lean](Part%2009%20-%20Invited%20Problems/65%20-%20Topology%20in%20North%20Bay%20-%20some%20problems%20in%20continuum%20theory%2C%20dimension%20theory%20and%20selections/Chapter65.lean) | Pass | `2bfc21fd311da466dafa0723927a2cc3897f6c4669ac5b9d83bec19ab3d94969` |
| 66 | [Chapter66.lean](Part%2009%20-%20Invited%20Problems/66%20-%20Moscow%20questions%20on%20topological%20algebra/Chapter66.lean) | Pass | `c0bb6d3f260d27004fc5ef712c621e71fb09b744730ec0ca06527f6e38c1e4d7` |
| 67 | [Chapter67.lean](Part%2009%20-%20Invited%20Problems/67%20-%20Some%20problems%20from%20George%20Mason%20University/Chapter67.lean) | Pass | `0fa4e77c05e9cce8c8a73253fb8834eb03cb4ecaa49ff7e255bebf6e5efd158a` |
| 68 | [Chapter68.lean](Part%2009%20-%20Invited%20Problems/68%20-%20Some%20problems%20on%20generalized%20metrizable%20spaces/Chapter68.lean) | Pass | `9e869af31c4e15d776b65bdcc17546467ca2a5a042a98532e14d031fe864857a` |
| 69 | [Chapter69.lean](Part%2009%20-%20Invited%20Problems/69%20-%20Problems%20from%20the%20Madrid%20Department%20of%20Geometry%20and%20Topology/Chapter69.lean) | Pass | `24bb029187974403cdf3858ede6db4aade89c732b9400cff6f04d193d722eca6` |
| 70 | [Chapter70.lean](Part%2009%20-%20Invited%20Problems/70%20-%20Cardinal%20sequences%20and%20universal%20spaces/Chapter70.lean) | Pass | `13596f04f75274af9476057acc168805be5b6b10d96361b3be92deb80c50c500` |
